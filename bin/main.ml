open Asystent_lib
open Syntax
open Kernel
open Zipper
open Peano

(* definicja własności indukcji *)

let phi_n n_term = Peano.eq (Peano.plus n_term Peano.zero) n_term (*tworzy formułę t+0=t dla termu*)
let property = Forall("n", phi_n (Var "n")) (*∀n. n+0=n*)

let induction_axiom = Peano.get_induction_axiom "n" (phi_n (Var "n")) (*Generowanie aksjomatu indukcji*)
(*P(0)→(∀n. P(n)→P(s(n)))→∀n. P(n)*)

let pr_lemma2 = Zipper([], Hole([], property)) 

let pr_step1 = apply_assm_logic induction_axiom pr_lemma2 (*ind. A→B→C - podwójna implikacja - apply_assm_logic zdejmie teze i dopasuje*)

(*
Udowodnienie Bazy - CEL (0+0=0)
Użyjemy aksjomatu PlusZ: ∀x 0+x=x
*)

(* pobieramy aksjomat: ∀x. 0 + x = x *)
let plus_z_ax = Peano.axiom_plus_z

(* podstawiamy z() za x: 0 + 0 = 0 *)
let plus_z_0 = Logic.forall_e Peano.zero plus_z_ax

let pr_base_done = apply_assm_logic plus_z_0 pr_step1 (*Czy konkluzja twierdzenia (0 + 0 = 0) pasuje do celu? *)

(*CEL - krok ind. ∀n. (n+0=n→s(n)+0=s(n))*)

let pr_step_goal = next pr_base_done (* Wykonaj po udowodnieniu bazy *)

(*Zdejmujemy kwant. *)
let pr_step_2 = intro_forall pr_step_goal

(* Wprowadzamy założenie (Hipotezę Indukcyjną) *)

let pr_step_3 = intro "IH" pr_step_2
 (*jeśli cel to implikacja A->B to intro zakłada A*)
(*czyli nasze n+0=n*)

let ax_plus_s = Peano.axiom_plus_s(*: ∀n,m.s(n)+m=s(n+m).*)

(*Specjalizujemy go kolejno dla n i 0 *)
let th_specialized = 
  let th1 = Logic.forall_e (Var "n") ax_plus_s in
  Logic.forall_e Peano.zero th1

(* Teraz th_specialized to twierdzenie: S(n)+0=S(n+0) *)

(*
Eliminacja Równości - "Skoro n+0=n, to S(n+0)=S(n)"
Aksjomat eliminacji dla równości
*)

(* phi to własność: S(n) + 0 = S(n) *)
let x_var = "x"
let phi = Peano.eq (Peano.plus (Peano.succ (Var "n")) Peano.zero) (Peano.succ (Var x_var))

let eq_elim_ax = Peano.axiom_eq_elim x_var phi

(*podstawiamy n+0=n w S(n+0)=S(n) za n+0*)

let leibniz_step = 
  let th1 = Logic.forall_e (Peano.plus (Var "n") Peano.zero) eq_elim_ax in
  let th2 = Logic.forall_e (Var "n") th1 in
  th2 


(* PRZECHODNIOŚĆ *)
let trans_ax = 
  let a = Peano.plus (Peano.succ (Var "n")) Peano.zero in
  let b = Peano.succ (Peano.plus (Var "n") Peano.zero) in
  let c = Peano.succ (Var "n") in
  (* Formuła: b=c -> a=c (przy założeniu a=b) *)
  let phi = Peano.eq a (Var "c_var") in
  let eq_el = Peano.axiom_eq_elim "c_var" phi in
  let th1 = Logic.forall_e b eq_el in
  let th2 = Logic.forall_e c th1 in
  th2

(* Aplikujemy przechodniość do celu S(n)+0 = S(n) *)
(* To stworzy dwie dziury: najpierw na S(n+0)=S(n), potem na S(n)+0=S(n+0) *)
let pr_a = apply_assm_logic trans_ax pr_step_3
(* Chcemy twierdzenie S(n+0) = S(n) *)

let refl_ax = Logic.axiom (Forall("x", Peano.eq (Var "x") (Var "x"))) (* aksjomat zwrotności *)

let proof_of_step =
  let n_plus_0 = Peano.plus (Var "n") Peano.zero in
  let n = Var "n" in
  (* phi(x) to: S(n+0) = S(x) *)
  let phi = Peano.eq (Peano.succ n_plus_0) (Peano.succ (Var "x")) in
  let ax = Peano.axiom_eq_elim "x" phi in
   
  (* (n+0 = n) -> (S(n+0) = S(n+0)) -> (S(n+0) = S(n)) *)
  let th1 = Logic.forall_e n_plus_0 ax in
  let th2 = Logic.forall_e n th1 in 
   
  (*IH: n+0 = n *)
  let ih_thm = Logic.assume (Peano.eq n_plus_0 n) in
   
  (* (S(n+0) = S(n+0)) -> S(n+0) = S(n) *)
  let step1 = Logic.imp_e th2 ih_thm in
   
  (* refl dla S(n+0) *)
  let refl = Logic.forall_e (Peano.succ n_plus_0) refl_ax in
  Logic.imp_e step1 refl

(* Łatamy pierwszą dziurę (S(n+0) = S(n)) dowodem *)
let pr_b = apply_assm_logic proof_of_step pr_a

(* Przechodzimy do drugiej dziury *)
(* To przeniesie do celu: S(n) + 0 = S(n+0) *)
let pr_c = next pr_b

(* Używamy th_specialized (PlusS) *)
let pr_d = apply_assm_logic th_specialized pr_c

(* Jeśli w Hole jest 'Complete', to znaczy, że krok ind. jest gotowy *)
let pr_e = next pr_d

(* W pr_e mamy już udowodnione S(n)+0 = S(n). 
      Musimy przejść do ramki, która czeka na S(n)+0 = S(n+0) *)
let pr_fix_1 = next pr_e


let pr_fix_2 = apply_assm_logic th_specialized pr_fix_1
(*wracamy do korzenia*)
let push_1 = next pr_fix_2

let push_2 = next push_1

let push_3 = next push_2

let push_4 = next push_3

(* Teraz Zipper powinien mieć wszystko. zwijamy *)
let lemma2_final_internal = next push_4

(*
subproof ma status Complete, co oznacza, że dziura została załatana dowodem S(n)+0=S(n+0). 
Teraz musimy uruchomić mechanizm zwijania ramek, aby asystent połączył te wszystkie kawałki w dowód końcowy
*)

let final_push = apply_assm_logic (match push_3 with Zipper(_, Complete th) -> th | _ -> failwith "!") lemma2_final_internal

let final_right_additive_ident = finish_proof final_push

let n_var = Var "n"
let m_var = Var "m"
let sm_var = Peano.succ m_var
let phi_3 = Peano.eq (Peano.plus n_var sm_var) (Peano.succ (Peano.plus n_var m_var))
let induction_ax_3 = Peano.get_induction_axiom "n" phi_3

let final_goal = 
  match induction_ax_3.conclusion with
  | Imp(_, Imp(_, goal)) -> goal
  | _ -> failwith "To nie jest aksjomat indukcji!"

let pr_start_l3 = apply_assm_logic induction_ax_3 (Zipper ([], Hole ([], final_goal)))
let pr_step1_l3 = next pr_start_l3 

let zero = Peano.zero

let refl_ax_l3 = Logic.axiom (Forall("x", Peano.eq (Var "x") (Var "x")))

(* 0 + S(m) = S(m) *)
let base_l = Logic.forall_e (Peano.succ m_var) Peano.axiom_plus_z

(* S(0 + m) = S(m) *)
let base_r_inner = Logic.forall_e m_var Peano.axiom_plus_z
let phi_base = Peano.eq (Peano.succ (Peano.plus zero m_var)) (Peano.succ (Var "x"))
let eq_elim_base = Peano.axiom_eq_elim "x" phi_base
let base_r = 
  let s1 = Logic.forall_e (Peano.plus zero m_var) eq_elim_base in
  let s2 = Logic.forall_e m_var s1 in
  let s3 = Logic.imp_e s2 base_r_inner in
  let refl_s0m = Logic.forall_e (Peano.succ (Peano.plus zero m_var)) refl_ax_l3 in
  Logic.imp_e s3 refl_s0m

let base_r_rev = 
  let a = Peano.succ (Peano.plus zero m_var) in (* S(0+m) *)
  let b = Peano.succ m_var in                   (* S(m) *)
  let phi = Peano.eq (Var "x") a in
  let ax_sym = Peano.axiom_eq_elim "x" phi in
   
  let s1 = Logic.forall_e a ax_sym in
  let s2 = Logic.forall_e b s1 in
   
  let s3 = Logic.imp_e s2 base_r in
   
  let refl_a = Logic.forall_e a refl_ax_l3 in
  Logic.imp_e s3 refl_a

let th_base_final_lemma3 = 
  let phi = Peano.eq (Peano.plus zero (Peano.succ m_var)) (Var "x") in
  let ax_trans = Peano.axiom_eq_elim "x" phi in
  let t1 = Logic.forall_e (Peano.succ m_var) ax_trans in
  let t2 = Logic.forall_e (Peano.succ (Peano.plus zero m_var)) t1 in
  let t3 = Logic.imp_e t2 base_r_rev in
  Logic.imp_e t3 base_l

let ih_term = Peano.eq (Peano.plus n_var sm_var) (Peano.succ (Peano.plus n_var m_var))
let ih_thm = Logic.assume ih_term

let step_l = Logic.forall_e sm_var (Logic.forall_e n_var Peano.axiom_plus_s)

let phi_step = Peano.eq (Peano.plus (Peano.succ n_var) sm_var) (Peano.succ (Var "x"))
let eq_elim_step = Peano.axiom_eq_elim "x" phi_step
let step_mid = 
  let s1 = Logic.forall_e (Peano.plus n_var sm_var) eq_elim_step in
  let s2 = Logic.forall_e (Peano.succ (Peano.plus n_var m_var)) s1 in
  let s3 = Logic.imp_e s2 ih_thm in
  Logic.imp_e s3 step_l

let step_r_sym = 
  let a = Peano.plus (Peano.succ n_var) m_var in
  let b = Peano.succ (Peano.plus n_var m_var) in
  let phi = Peano.eq (Var "x") a in
  let ax_sym = Peano.axiom_eq_elim "x" phi in
  let raw = Logic.forall_e m_var (Logic.forall_e n_var Peano.axiom_plus_s) in
  let s1 = Logic.forall_e a ax_sym in
  let s2 = Logic.forall_e b s1 in
  let s3 = Logic.imp_e s2 raw in
  let refl_a = Logic.forall_e a refl_ax_l3 in
  Logic.imp_e s3 refl_a

let th_step_final = 
  let phi = Peano.eq (Peano.plus (Peano.succ n_var) sm_var) (Peano.succ (Var "x")) in
  let eq_elim_f = Peano.axiom_eq_elim "x" phi in
  let f1 = Logic.forall_e (Peano.succ (Peano.plus n_var m_var)) eq_elim_f in
  let f2 = Logic.forall_e (Peano.plus (Peano.succ n_var) m_var) f1 in
  let f3 = Logic.imp_e f2 step_r_sym in
  Logic.imp_e f3 step_mid

let pr_lemma3_b = apply_assm_logic th_base_final_lemma3 pr_step1_l3
let pr_lemma3_s_hole = next pr_lemma3_b
let pr_n_l3 = intro_forall pr_lemma3_s_hole
let pr_ih_l3 = intro "IH" pr_n_l3
let pr_lemma3_s_done = apply_assm_logic th_step_final pr_ih_l3
let pr_finalizing_l3 = next (next (next pr_lemma3_s_done))

let final_theorem_obj_l3 = match pr_finalizing_l3 with
  | Zipper (_, Complete th) -> th
  | _ -> failwith "Nadal nie mam Lemma 3 w Complete"

let lemma3_final_complete = Logic.forall_i "m" final_theorem_obj_l3

let n = Var "n"
let m = Var "m"
let refl_ax_comm = Logic.axiom (Forall("z", Peano.eq (Var "z") (Var "z")))

let th_left_comm = Logic.forall_e m Peano.axiom_plus_z
let lemma2_thm_comm = match final_right_additive_ident with Done th -> th | _ -> failwith "Brak Lemmatu 2"
let th_m_plus_0_comm = Logic.forall_e m lemma2_thm_comm

let th_right_sym_comm = 
  let a = Peano.plus m zero in
  let b = m in
  let phi = Peano.eq (Var "x") a in
  let ax_sym = Peano.axiom_eq_elim "x" phi in
  let s1 = Logic.forall_e a ax_sym in
  let s2 = Logic.forall_e b s1 in
  let s3 = Logic.imp_e s2 th_m_plus_0_comm in
  let refl_a = Logic.forall_e a refl_ax_comm in
  Logic.imp_e s3 refl_a 

let th_comm_base = 
  let x = Peano.plus zero m in
  let y = m in
  let z = Peano.plus m zero in
  let phi = Peano.eq x (Var "v") in
  let eq_el = Peano.axiom_eq_elim "v" phi in
  let s1 = Logic.forall_e y eq_el in
  let s2 = Logic.forall_e z s1 in    
  let s3 = Logic.imp_e s2 th_right_sym_comm in
  Logic.imp_e s3 th_left_comm 

let phi_comm = Peano.eq (Peano.plus n m) (Peano.plus m n)
let induction_comm = Peano.get_induction_axiom "n" phi_comm

let pr_start_comm = Zipper ([], Hole ([], Forall("n", phi_comm)))
let pr_with_ind_comm = apply_assm_logic induction_comm pr_start_comm
let pr_base_hole_comm = next pr_with_ind_comm
let pr_base_done_comm = apply_assm_logic th_comm_base pr_base_hole_comm
let pr_step_goal_comm = next pr_base_done_comm 

let l3_spec_comm = 
  let step1 = Logic.forall_e n lemma3_final_complete in 
  Logic.forall_e m step1                              

let l3_rev_comm = 
  let a = Peano.plus m (Peano.succ n) in
  let b = Peano.succ (Peano.plus m n) in
  let phi = Peano.eq (Var "x") a in
  let ax_sym = Peano.axiom_eq_elim "x" phi in
  let s1 = Logic.forall_e a ax_sym in
  let s2 = Logic.forall_e b s1 in
  let s3 = Logic.imp_e s2 l3_spec_comm in
  let refl_a = Logic.forall_e a refl_ax_comm in
  Logic.imp_e s3 refl_a

let step_mid_comm = 
  let step_left = Logic.forall_e m (Logic.forall_e n Peano.axiom_plus_s) in
  let ih_assm = Logic.assume (Peano.eq (Peano.plus n m) (Peano.plus m n)) in
  let phi = Peano.eq (Peano.plus (Peano.succ n) m) (Peano.succ (Var "x")) in
  let ax_eq = Peano.axiom_eq_elim "x" phi in
  let s1 = Logic.forall_e (Peano.plus n m) ax_eq in
  let s2 = Logic.forall_e (Peano.plus m n) s1 in
  let s3 = Logic.imp_e s2 ih_assm in
  Logic.imp_e s3 step_left

let th_comm_step_final = 
  let x = Peano.plus (Peano.succ n) m in
  let y = Peano.succ (Peano.plus m n) in
  let z = Peano.plus m (Peano.succ n) in
  let phi = Peano.eq x (Var "v") in
  let eq_el = Peano.axiom_eq_elim "v" phi in
  let t1 = Logic.forall_e y eq_el in
  let t2 = Logic.forall_e z t1 in
  let t3 = Logic.imp_e t2 l3_rev_comm in
  Logic.imp_e t3 step_mid_comm

let pr_n_comm = intro_forall pr_step_goal_comm
let pr_ih_comm = intro "IH" pr_n_comm
let pr_step_done_comm = apply_assm_logic th_comm_step_final pr_ih_comm

let pr_final_comm = pr_step_done_comm 
  |> next |> next |> next |> next 

let th_step_comm = match pr_final_comm with 
  | Zipper(_, Hole(_, phi)) -> { Logic.assumptions = []; conclusion = phi }
  | _ -> failwith "Coś nie tak z pr_final_comm"

let pr_complete_comm = apply_assm_logic th_step_comm pr_final_comm
let commutativity_final = finish_proof pr_complete_comm

let phi_trans = Peano.eq (Var "x") (Var "z")
let pr_trans = Zipper ([], Hole ([("H1", Peano.eq (Var "x") (Var "y")); 
                                 ("H2", Peano.eq (Var "y") (Var "z"))], phi_trans))

let proof_step_trans = 
  let h1 = Logic.assume (Peano.eq (Var "x") (Var "y")) in
  let h2 = Logic.assume (Peano.eq (Var "y") (Var "z")) in
  let leibniz = Peano.axiom_eq_elim "v" (Peano.eq (Var "x") (Var "v")) in
  let s1 = Logic.forall_e (Var "y") leibniz in
  let s2 = Logic.forall_e (Var "z") s1 in
  let s3 = Logic.imp_e s2 h2 in
  Logic.imp_e s3 h1

let final_transitivity = apply_assm_logic proof_step_trans pr_trans |> finish_proof

(* DODATKOWA SEKCJA WYŚWIETLANIA WYNIKÓW *)
let print_theorem name th_result =
  match th_result with
  | Done th ->
      print_endline ("Udowodniono: " ^ name);
      print_endline ("Teza: " ^ string_of_formula th.Logic.conclusion);
      print_endline ""
  | _ -> 
      print_endline ("Błąd: Dowód " ^ name ^ " nie został ukończony.")

let () =
  print_theorem "Lemma 2 (n + 0 = n)" final_right_additive_ident;
  print_theorem "Lemma 3 (n+S(m)=S(n+m))" (Done lemma3_final_complete);
  print_theorem "Przemienność dodawania" commutativity_final;
