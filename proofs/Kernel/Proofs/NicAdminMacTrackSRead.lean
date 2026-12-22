import Lean
import Kernel.Proofs.NicAdminMacTrackSlot
import Kernel.Proofs.NicAdminMacSlotReplay
import Kernel.Proofs.NicAdminMacCopyRxCheck
import Kernel.Proofs.SlotPrivateCopy

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame TameX TameC KStack SCertX)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ServicePage : PhysRange := c6iMetalLayout.slotRange 0

def SlotOp (op : Form) (x : View) : Prop :=
  SlotLocal op x ∧ ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q

variable {p : Addr}

theorem off_one (off : ∀ i, i < 1 → ¬ ServicePage.contains (p + bump i)) : ¬ ServiceByte p := by
  have h := off 0 (by decide)
  rw [show p + bump 0 = p from BitVec.add_zero p] at h
  exact h

theorem read8_slotOp (p : Addr) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 1 → ¬ ServicePage.contains (p + bump i)) :
    SlotOp (Kernel.Proofs.Direct.HighCert.Form.read8 p r am) x :=
  ⟨read8_slot r am x (off_one off),fun _ _ _ mem => by cases mem⟩

theorem store8XD_slot (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ¬ ServiceByte p) : SlotLocal (Kernel.Proofs.Direct.HighCert.Form.store8X p rex r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Store x.ram (x.ea am (3+am.tail.length)) p 1 at g
  have o1 := one_off off
  exact ⟨⟨g.mapping,fun i hi => (fr _ (o1 i hi)) ▸ g.present i hi⟩,fun _ => rfl⟩

theorem store8XD_slotOp (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 1 → ¬ ServicePage.contains (p + bump i)) :
    SlotOp (Kernel.Proofs.Direct.HighCert.Form.store8X p rex r am) x := by
  refine ⟨store8XD_slot rex r am x (off_one off),?_⟩
  intro _ q v mem
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  exact off i hi

theorem store8X_slotOp (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 1 → ¬ ServicePage.contains (p + bump i)) :
    SlotOp (Form.store8X p rex r am) x := by
  refine ⟨store8X_slot rex r am x (off_one off),?_⟩
  intro _ q v mem
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  exact off i hi

theorem ATrackS.issueX {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : SlotModel.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameX pc op)
    (cont : ∀ sample, ATrackS w C K D J n ((op.eval x sample).apply x) Q) :
    ATrackS w C K D J (n+1) x Q :=
  .issue site ip g st (t.tameC x) cont

theorem ATrackS.memoryOp {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site D pc op) (pub : Direct.HighCert.Public w op) (priv : C → ∀ y, SlotOp op y)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameC pc op x)
    (cont : ∀ sample, ATrackS w C K D J n ((op.eval x sample).apply x) Q) :
    ATrackS w C K D J (n+1) x Q :=
  .memory site pub (fun c y => (priv c y).1) (fun c => (priv c x).2) ip g log st t cont

theorem ATrackS.memoryOpX {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site D pc op) (pub : Direct.HighCert.Public w op) (priv : C → ∀ y, SlotOp op y)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameX pc op)
    (cont : ∀ sample, ATrackS w C K D J n ((op.eval x sample).apply x) Q) :
    ATrackS w C K D J (n+1) x Q :=
  ATrackS.memoryOp site pub priv ip g log st (t.tameC x) cont

variable {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackS.self (h : ATrackS w C K D J n x Q) : ATrackS w C K D J n x Q := h

theorem ATrackS.keep (h : ATrackS w C K D J n x Q) :
    ATrackS w C K D J n x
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
  | @memory _ z _ _ op site pub slot off ip g logz st tm _ ih =>
    refine .memory site pub slot off ip g logz st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

open Lean Elab Command

private def slotMap : List (Name × Name) :=
  [(``ATrackX,``ATrackS),(``ATrackX.done,``ATrackS.done),(``ATrackX.issue,``ATrackS.issueX),
   (``ATrackX.memory,``ATrackS.memoryOpX),(``ATrackX.bind,``ATrackS.bind),
   (``ATrackX.weaken,``ATrackS.weaken),(``ATrackX.mono,``ATrackS.mono),
   (``ATrackX.iterate,``ATrackS.iterate),(``ATrackX.atPc,``ATrackS.atPc),
   (``ATrackX.ofStack,``ATrackS.ofStack),(``ATrackX.keep,``ATrackS.keep),
   (``ATrackX.journal_outside,``ATrackS.journal_outside),(``ATrackX.toP,``ATrackS.toP),
   (``ATrackX.toC,``ATrackS.self),
   (``ATrackC,``ATrackS),(``ATrackC.done,``ATrackS.done),(``ATrackC.issue,``ATrackS.issue),
   (``ATrackC.memory,``ATrackS.memoryOp),(``ATrackC.bind,``ATrackS.bind),
   (``ATrackC.weaken,``ATrackS.weaken),(``ATrackC.mono,``ATrackS.mono),
   (``ATrackC.iterate,``ATrackS.iterate),(``ATrackC.atPc,``ATrackS.atPc),
   (``ATrackC.ofStack,``ATrackS.ofStack),(``ATrackC.journal_outside,``ATrackS.journal_outside),
   (``ATrackC.toP,``ATrackS.toP),
   (``SysTransition.PrivateLocal,``SlotOp),
   (``SysTransition.read8_private,``read8_slotOp),
   (``SysTransition.store8X_private,``store8XD_slotOp),
   (`Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.store8X_private,``store8X_slotOp),
   (``Kernel.Spec.PageTable.privatePage,``ServicePage)]

private def slotTarget (n : Name) : Name :=
  `Kernel.Proofs.Direct.SlotModel.StackCopyS.Local ++ n

private def mapSlot (env : Environment) (n : Name) : Option Name :=
  match slotMap.find? (·.1 == n) with
  | some (_,m) => some m
  | none => if env.contains (slotTarget n) then some (slotTarget n) else none

private def needsSlot (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => (mapSlot env n).isSome

private def swapSlot (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (mapSlot env n).map fun m => .const m us
    | _ => none

private def inScopeS (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private partial def visitS (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (mapSlot env n).isSome then return
  match env.find? n with
  | some (.thmInfo d) =>
    for c in d.type.getUsedConstants do
      if inScopeS c then visitS c
    unless needsSlot (← getEnv) d.type do return
    for c in d.value.getUsedConstants do
      if inScopeS c then visitS c
    let env ← getEnv
    let name := slotTarget n
    let type := swapSlot env d.type
    let value := swapSlot env d.value
    try
      addDecl (.thmDecl { name, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "Slot recheck failed for {n}\n{ex.toMessageData}"
  | some (.defnInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScopeS c then visitS c
    let env ← getEnv
    unless needsSlot env d.type || needsSlot env d.value do return
    let name := slotTarget n
    let type := swapSlot env d.type
    let value := swapSlot env d.value
    try
      addDecl (.defnDecl { name, type, value, levelParams := d.levelParams, hints := d.hints, safety := d.safety })
    catch ex =>
      throwError "Slot recheck failed for definition {n}\n{ex.toMessageData}"
  | _ => return

elab "tames_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| liftCoreM ((visitS n).run {})
  unless (← getEnv).contains (slotTarget n) do
    throwError "No slot form produced for {n} (its statement has no RX-skip track)"

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.memcpy_tameP
end Kernel.Proofs.Direct.SlotModel.HighCert
