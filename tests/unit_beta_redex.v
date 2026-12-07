(*****************************************************************************)
(*                            *                    Trocq                     *)
(*  _______                   *       Copyright (C) 2023 Inria & MERCE       *)
(* |__   __|                  *    (Mitsubishi Electric R&D Centre Europe)   *)
(*    | |_ __ ___   ___ __ _  *       Cyril Cohen <cyril.cohen@inria.fr>     *)
(*    | | '__/ _ \ / __/ _` | *       Enzo Crance <enzo.crance@inria.fr>     *)
(*    | | | | (_) | (_| (_| | *   Assia Mahboubi <assia.mahboubi@inria.fr>   *)
(*    |_|_|  \___/ \___\__, | ************************************************)
(*                        | | * This file is distributed under the terms of  *)
(*                        |_| * GNU Lesser General Public License Version 3  *)
(*                            * see LICENSE file for the text of the license *)
(*****************************************************************************)

From Trocq Require Import Stdlib Trocq.

Set Universe Polymorphism.

Section BetaRedex.
    Variable (U : Type) (U' : Type).

    Variable (fU : U' -> U).
    Definition RU := mkParam01 fU.
    Trocq Use RU.

    Goal ((forall (H : Type -> Type), (fun (H0 : Type) => H0 -> U) (H U))).
        trocq.
        enough (x : forall (H' : Type -> Type), (fun (H0 : Type) => H0 -> U') (H' U')).
    Abort.

    Variable (T : Type -> Type -> Type) (T' : Type -> Type -> Type).
    Variable (RT : forall (A A' : Type) (RA : Param01.Rel A A')
        (B B' : Type) (RB : Param01.Rel B B'),
        Param01.Rel (T A B) (T' A' B')).
    Variable (RT0 : forall (A A' : Type) (RA : A -> A' -> Type)
        (B B' : Type) (RB : B -> B' -> Type),
        (T A B) -> (T' A' B') -> Type).
    
    Trocq Register RT rel RT0.

    Goal ((fun (H : Type -> T unit unit -> Type) =>
            forall (B : Type),
            (fun (H0 : T unit unit -> Type) =>
             forall H1 : T unit unit,
                (fun H2 : Type => (fun m : Type => m) H2 -> T unit unit) (H0 H1)
            ) (H B)
    ) (fun t _ => t)).
        trocq.
        enough (x : ((fun (H : Type -> T' unit unit -> Type) =>
                forall (B : Type),
                (fun (H0 : T' unit unit -> Type) =>
                forall H1 : T' unit unit,
                    (fun H2 : Type => (fun m : Type => m) H2 -> T' unit unit) (H0 H1)
                ) (H B)
            ) (fun t _ => t))).
    Abort.


End BedaRedexType.


