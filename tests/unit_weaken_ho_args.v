From Trocq Require Import Stdlib Trocq.
Import HoTTNotations.
Set Universe Polymorphism.

Definition RN := id_Param44 nat.
Trocq Use RN.
Definition R0 : RN O O.
  reflexivity.
Defined.
Trocq Use R0.

Definition ReifyGoal_cmd_0 (T : Type) (caseSeq: nat -> T -> nat -> T -> T) (caseAssign: nat -> nat -> T)
  (caseUpdate: nat -> nat -> nat -> T) (caseIf: nat -> nat -> T -> nat -> T -> T) (caseWhile: nat -> nat -> T -> T)
  (caseCall: nat -> nat -> nat -> T) := Unit.

Definition RReifyGoal_cmd_0
  T T' (RT: Param00.Rel T T')
  caseSeq caseSeq'
  (RSeq: 
    forall c1 ec1,
      RN c1 ec1 ->
      forall r1 er1,
        RT r1 er1 ->
        forall c2 ec2,
          RN c2 ec2 ->
          forall r2 er2,
            RT r2 er2 ->
            RT (caseSeq c1 r1 c2 r2) (caseSeq' ec1 er1 ec2 er2)
  )
  caseAssign caseAssign'
  (RAssign:
    forall c1 ec1,
      RN c1 ec1 ->
      forall c2 ec2,
        RN c2 ec2 ->
        RT (caseAssign c1 c2) (caseAssign' ec1 ec2)
  )
  caseUpdate caseUpdate'
  (RUpdate:
    forall c1 ec1,
      RN c1 ec1 ->
      forall c2 ec2,
        RN c2 ec2 ->
        forall c3 ec3,
          RN c3 ec3 ->
          RT (caseUpdate c1 c2 c3) (caseUpdate' ec1 ec2 ec3)
  )
  caseIf caseIf'
  (RIf:
    forall t et,
      RN t et ->
      forall c1 ec1,
        RN c1 ec1 ->
        forall r1 er1,
          RT r1 er1 ->
          forall c2 ec2,
            RN c2 ec2 ->
            forall r2 er2,
              RT r2 er2 ->
              RT (caseIf t c1 r1 c2 r2) (caseIf' et ec1 er1 ec2 er2)
  )
  caseWhile caseWhile'
  (RWhile:
    forall t et,
      RN t et ->
      forall c ec,
        RN c ec ->
        forall r er,
          RT r er ->
          RT (caseWhile t c r) (caseWhile' et ec er)
  )
  caseCall caseCall'
  (RCall:
    forall c1 ec1,
      RN c1 ec1 ->
      forall c2 ec2,
        RN c2 ec2 ->
        forall c3 ec3,
          RN c3 ec3 ->
          RT (caseCall c1 c2 c3) (caseCall' ec1 ec2 ec3)
  )
  :
  Param01.Rel
    (ReifyGoal_cmd_0 T caseSeq caseAssign caseUpdate caseIf caseWhile caseCall)
    (ReifyGoal_cmd_0 T' caseSeq' caseAssign' caseUpdate' caseIf' caseWhile' caseCall').
Proof.
Admitted.

Trocq Use RReifyGoal_cmd_0.

Goal ReifyGoal_cmd_0 nat (fun _ _ _ _ : nat => O) (fun _ _ : nat => O) (fun _ _ _ : nat => O) (fun _ _ _ _ _ : nat => O)
  (fun _ _ _ : nat => O) (fun _ _ _ : nat => O).
trocq.
Abort.
