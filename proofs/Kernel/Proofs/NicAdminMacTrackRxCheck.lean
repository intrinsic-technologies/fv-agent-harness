import Kernel.Proofs.NicAdminMacTameRxCheck
import Kernel.Proofs.HighCertPublicTrack
import Kernel.Proofs.NicAdminMacWritePipe

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame TameX KStack SCertX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ATrackX (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackX w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → TameX pc op →
      (∀ sample, ATrackX w C K D J n ((op.eval x sample).apply x) Q) → ATrackX w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → TameX pc op →
      (∀ sample, ATrackX w C K D J n ((op.eval x sample).apply x) Q) → ATrackX w C K D J (n+1) x Q

variable {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackX.toP (h : ATrackX w C K D J n x Q) : ATrackTP w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t.tame ih
  | memory s pub priv eq g log st t _ ih => exact .memory s pub priv eq g log st t.tame ih

theorem ATrackX.mono (h : ATrackX w C K D J n x Q) (sub : ∀ p, K' p → K p) :
    ATrackX w C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s pub priv eq g log st t _ ih =>
    exact .memory s pub priv eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

theorem ATrackX.bind (h : ATrackX w C K D J n x Q)
    (next : ∀ y, Q y → ATrackX w C K D J k y R) : ATrackX w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub priv eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub priv eq g log st t fun sample => ih sample next

theorem ATrackX.weaken (h : ATrackX w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackX w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackX.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackX w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackX w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrackX.atPc (eq : x.pc = pc) (p : ATrackX w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackX w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem ATrackX.ofStack (h : SCertX n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackX w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe tame _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) tame ih

theorem ATrackX.keep (h : ATrackX w C K D J n x Q) :
    ATrackX w C K D J n x
      (fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) := by
  induction h with
  | done p => exact .done ⟨p,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g st tm _ ih =>
    refine .issue site ip g st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp
  | @memory _ z _ _ op site pub priv ip g logz st tm _ ih =>
    refine .memory site pub priv ip g logz st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

theorem ATrackX.journal_outside
    (h : ATrackX w C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    ATrackX w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site pub priv ip g logz st tm _ ih =>
    exact .memory site pub priv ip g (fun s p v mem nw => (logz s p v mem nw).resolve_left nw)
      st tm ih

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform

theorem tameX_of_tame {pc : Addr} {op : Form} (t : Tame pc op)
    (rx : (pc != FsRun.lm.rxCopyEntryPc) = true) : TameX pc op := by
  refine ⟨t,fun h => ?_⟩
  rw [h] at rx
  simp at rx

open Lean Elab Command

private def mapped : List (Name × Name) :=
  [(``SlotModel.Cert,``SCertX),(``SlotModel.Cert.done,``SCertX.done),
   (``SlotModel.Cert.bind,``RulesX.bind),
   (``SCert,``SCertX),(``SCert.done,``SCertX.done),(``Rules.bind,``RulesX.bind),
   (``HighCert.ATrackTP,``HighCert.ATrackX),(``HighCert.ATrackTP.done,``HighCert.ATrackX.done),
   (``HighCert.ATrackTP.bind,``HighCert.ATrackX.bind),
   (``HighCert.ATrackTP.weaken,``HighCert.ATrackX.weaken),
   (``HighCert.ATrackTP.mono,``HighCert.ATrackX.mono),
   (``HighCert.ATrackTP.iterate,``HighCert.ATrackX.iterate),
   (``HighCert.ATrackTP.atPc,``HighCert.ATrackX.atPc),
   (``HighCert.ATrackTP.ofStack,``HighCert.ATrackX.ofStack),
   (``HighCert.ATrackTP.keep,``HighCert.ATrackX.keep),
   (``HighCert.ATrackTP.journal_outside,``HighCert.ATrackX.journal_outside)]

private def isMapped (n : Name) : Bool := mapped.any (·.1 == n)

private def subjects : List Name := [``SlotModel.Cert,``SCert,``HighCert.ATrackTP]

private def issueSite (t : Expr) : Option (Name × Nat × Nat × Option Nat) :=
  if t.isAppOfArity ``SlotModel.Cert.issue 8 then some (``SlotModel.Cert.issue,3,4,none)
  else if t.isAppOfArity ``SCert.issue 11 then some (``SCert.issue,3,4,some 9)
  else if t.isAppOfArity ``HighCert.ATrackTP.issue 16 then some (``HighCert.ATrackTP.issue,8,9,some 14)
  else if t.isAppOfArity ``HighCert.ATrackTP.memory 19 then some (``HighCert.ATrackTP.memory,8,9,some 17)
  else none

private def symbolic (e : Expr) : Bool :=
  (e.find? fun t => match issueSite t with
    | some (_,ip,_,_) => (t.getAppArgs[ip]!).hasLooseBVars || (t.getAppArgs[ip]!).hasFVar
    | none => false).isSome

abbrev TamexM := StateRefT (NameMap Bool) CoreM

private partial def unfoldAll (env : Environment) (inl : Name → Bool) (e : Expr) (fuel : Nat) : Expr :=
  match fuel with
  | 0 => e
  | fuel+1 =>
    let e' := e.replace fun t =>
      match t.getAppFn with
      | .const n us =>
        if inl n then
          match env.find? n with
          | some (.thmInfo d) => some ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs)
          | _ => none
        else none
      | _ => none
    if e' == e then e else unfoldAll env inl e' fuel

private def mentions (e : Expr) : Bool := subjects.any fun s => e.getUsedConstants.contains s

private partial def classify (n : Name) : TamexM Bool := do
  if let some b := (← get).find? n then return b
  let env ← getEnv
  let some (.thmInfo d) := env.find? n | do modify (·.insert n false); return false
  if isMapped n || !mentions d.type then
    modify (·.insert n false)
    return false
  for dep in d.value.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      discard <| classify dep
  let st ← get
  let inl := fun m => (st.find? m).getD false
  let v := unfoldAll env inl d.value 64
  let b := symbolic v
  modify (·.insert n b)
  return b

private def targetT (n : Name) : Name :=
  match mapped.find? (·.1 == n) with
  | some (_,m) => m
  | none => `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local ++ n

private partial def convertT (e : Expr) : Expr :=
  e.replace fun t =>
    match issueSite t with
    | some (c,ip,io,slot) =>
      let args := t.getAppArgs.map convertT
      match slot with
      | none =>
        let safe := mkLambda `sample .default (mkConst ``Sample) (mkConst ``InStack.nil)
        let tm := mkAppN (mkConst ``tameX_auto)
          #[args[ip]!,args[io]!,args[5]!,mkConst ``bool_true_rfl,mkConst ``mxField_rfl,
            mkConst ``bool_true_rfl]
        some (mkApp (mkApp (mkAppN (mkConst ``SCertX.issue) args) safe) tm)
      | some ti =>
        let tx := mkAppN (mkConst ``tameX_of_tame) #[args[ip]!,args[io]!,args[ti]!,mkConst ``bool_true_rfl]
        let ctor := if c == ``SCert.issue then ``SCertX.issue
          else if c == ``HighCert.ATrackTP.issue then ``HighCert.ATrackX.issue
          else ``HighCert.ATrackX.memory
        some (mkAppN (mkConst ctor) (args.set! ti tx))
    | none => none

private def replayT (env : Environment) (inl : Name → Bool) (e : Expr) : Expr :=
  (convertT (unfoldAll env inl e 64)).replace fun t => match t with
    | .const n us => if env.contains (targetT n) then some (mkConst (targetT n) us) else none
    | _ => none

private partial def recheckT (n : Name) : TamexM Unit := do
  let env ← getEnv
  if env.contains (targetT n) then return
  let some (.thmInfo d) := env.find? n | return
  unless mentions d.type do return
  if ← classify n then return
  let st ← get
  let inl := fun m => (st.find? m).getD false
  for dep in (unfoldAll env inl d.value 64).getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      unless isMapped dep do recheckT dep
  let env ← getEnv
  try
    let type := replayT env inl d.type
    let value := replayT env inl d.value
    addDecl (.thmDecl { name := targetT n, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "RX-skip recheck failed for {n}\n{ex.toMessageData}"

elab "tamex_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| liftCoreM ((recheckT n).run {})
  unless (← getEnv).contains (targetT n) do
    throwError "No RX-skip form produced for {n} (generic step lemma, or not a certificate)"

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
tamex_read PrepCopy.Pipe.writeEntryTameP
tamex_read PrepCopy.Pipe.writeTameP
end Kernel.Proofs.Direct.SlotModel.StackCopy
