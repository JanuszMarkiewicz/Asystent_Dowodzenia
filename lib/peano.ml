open Syntax
open Kernel

(* Moduł Peano *)

module Peano = struct
  let zero = Sym("z", [])
  let succ n = Sym("s", [n])
  let plus a b = Sym("+", [a; b])
  let eq a b = Rel("=", [a; b])

  let axiom_plus_z = Logic.axiom (Forall("x", eq (plus zero (Var "x")) (Var "x"))) (*∀x. 0+x=x*)
   
  let axiom_plus_s = Logic.axiom ( (*∀n,m. s(n)+m=s(n+m)*)
    Forall("n", Forall("m", 
      eq (plus (succ (Var "n")) (Var "m")) (succ (plus (Var "n") (Var "m")))
    ))
  )

  let get_induction_axiom x_var phi = (*P(0)→(∀n. P(n)→P(s(n)))→∀n. P(n)*)
    let n_var = "n" in
    let base = subst_formula x_var zero phi in
    let step_body = Imp(subst_formula x_var (Var n_var) phi, 
                        subst_formula x_var (succ (Var n_var)) phi) in
    let step = Forall(n_var, step_body) in
    let conclusion = Forall(n_var, subst_formula x_var (Var n_var) phi) in
    Logic.axiom (Imp(base, Imp(step, conclusion)))

  let axiom_eq_elim x_var phi =
    let y, z = "y", "z" in
    let f = Forall(y, Forall(z, 
      Imp(eq (Var y) (Var z),
          Imp(subst_formula x_var (Var y) phi,
              subst_formula x_var (Var z) phi)))) in
    Logic.axiom f
end
