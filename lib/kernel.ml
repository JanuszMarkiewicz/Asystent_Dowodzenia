open Syntax

(* Jądro Logiczne - systemu dla Logiki Pierwszego Rzędu *)

module Logic = struct
  type theorem = {
    assumptions : formula list;
    conclusion : formula
  }

  let axiom phi = { assumptions = []; conclusion = phi }
  let assume phi = { assumptions = [phi]; conclusion = phi } (*{ϕ}⊢ϕ*)

  let imp_i phi th =
    { assumptions = List.filter (fun a -> a <> phi) th.assumptions;
      conclusion = Imp(phi, th.conclusion) }

  let imp_e th1 th2 =
    match th1.conclusion with
    | Imp(phi, psi) ->
        if phi = th2.conclusion then
          { assumptions = List.sort_uniq compare (th1.assumptions @ th2.assumptions);
            conclusion = psi }
        else 
          failwith ("imp_e: " ^ string_of_formula phi ^ " != " ^ string_of_formula th2.conclusion)
    | _ -> failwith "imp_e: to nie jest implikacja"

  let forall_i x th =
    if List.exists (fun a -> List.mem x (fv_formula a)) th.assumptions then
      failwith ("forall_i: zmienna " ^ x ^ " jest wolna w założeniach")
    else
      { assumptions = th.assumptions; conclusion = Forall(x, th.conclusion) }

  let forall_e t th =
    match th.conclusion with
    | Forall(x, phi) ->
        { assumptions = th.assumptions; conclusion = subst_formula x t phi }
    | _ -> failwith "forall_e: to nie jest kwantyfikator ogólny"

  let bot_e phi th =
    if th.conclusion = Bot then 
      { assumptions = th.assumptions; conclusion = phi }
    else 
      failwith "bot_e: twierdzenie nie kończy się fałszem"
end
