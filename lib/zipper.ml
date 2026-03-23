open Syntax
open Kernel

type subproof =
  | Hole of (string * formula) list * formula 
  | Complete of Logic.theorem

type frame =
  | FImpI of formula
  | FImpERight of subproof
  | FForallI of var  

type proof =
  | Zipper of frame list * subproof
  | Done of Logic.theorem

let go_up (ctx, sub) =
  let tag_assumptions formulas = 
    List.mapi (fun i f -> ("H" ^ string_of_int i, f)) formulas 
  in
  match ctx with
  | [] -> None
  | f :: rest ->
      match f, sub with
      | FForallI x, Complete th -> 
          Some (rest, Complete (Logic.forall_i x th))
      | FImpI phi, Complete th ->
          Some (rest, Complete (Logic.imp_i phi th))
      | FImpERight (Complete th_left), Complete th_right ->
          (try
             let res_th = Logic.imp_e th_left th_right in
             match res_th.Logic.conclusion with
             | Imp(a, b) -> 
                 Some (FImpERight (Complete res_th) :: rest, 
                       Hole (tag_assumptions res_th.Logic.assumptions, a))
             | _ -> Some (rest, Complete res_th)
           with Failure _ ->
             match th_left.Logic.conclusion with
             | Imp(a, b) when b = th_right.Logic.conclusion ->
                 Some (FImpERight (Complete th_left) :: rest, 
                       Hole (tag_assumptions th_right.Logic.assumptions, a))
             | _ -> failwith "Błąd: formuły nie pasują")
      | _ -> None

let rec qed_safe pf =
  match pf with
  | Zipper ([], Complete th) -> Done th
  | Zipper (ctx, sub) ->
      (match go_up (ctx, sub) with
       | Some (n_ctx, n_sub) -> qed_safe (Zipper (n_ctx, n_sub))
       | None -> failwith "qed: Nie wszystkie gałęzie są domknięte")
  | Done th -> Done th

let intro_forall pf = (*zdejmowanie ∀ z dziury*)
  match pf with
  | Zipper (ctx, Hole (gamma, Forall (x, phi))) ->
      Zipper (FForallI x :: ctx, Hole (gamma, phi))
  | _ -> failwith "intro_forall: cel nie jest kwantyfikatorem ogólnym"

let apply_logic_thm thm pf =
  match pf with
  | Zipper (ctx, Hole (gamma, phi)) ->
      if thm.Logic.conclusion = phi then
        Zipper (ctx, Complete thm)
      else
        failwith ("niedopasowanie: cel to " ^ string_of_formula phi ^ 
                  ", a twierdzenie daje " ^ string_of_formula thm.Logic.conclusion)
  | _ -> pf

let rec apply_assm_logic thm pf =
  let open Logic in
  match pf with
  | Zipper (ctx, Hole (gamma, phi)) ->
      if thm.conclusion = phi then
        Zipper (ctx, Complete thm)
      else 
        (match thm.conclusion with
         | Imp (a, b) ->
             let thm_b = { assumptions = thm.assumptions; conclusion = b } in
             (try
                let new_pf = apply_assm_logic thm_b pf in
                match new_pf with
                | Zipper (new_ctx, sub) -> 
                    Zipper (FImpERight (Complete thm) :: new_ctx, Hole (gamma, a))
                | _ -> failwith "error"
              with _ -> failwith "apply_assm_logic: nie pasuje")
         | _ -> failwith "apply_assm_logic: nie pasuje")
  | _ -> pf

let next pf =
  match pf with
  | Zipper (ctx, Complete th) ->
      (match go_up (ctx, Complete th) with
       | Some (new_ctx, new_sub) -> Zipper (new_ctx, new_sub)
       | None -> Done th)
  | _ -> pf

let intro name pf =
  match pf with
  | Zipper (ctx, Hole (gamma, Imp (a, b))) ->
      Zipper (FImpI a :: ctx, Hole ((name, a) :: gamma, b))
  | _ -> failwith "intro: cel nie jest implikacją"

let rec finish_proof pf =
  match pf with
  | Done th -> Done th
  | Zipper (ctx, sub) -> 
      let next_pf = next pf in
      if next_pf = pf then failwith "Utknąłem, jakaś ramka nie chce się zamknąć."
      else finish_proof next_pf
