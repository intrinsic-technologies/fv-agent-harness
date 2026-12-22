import Kernel.Proofs.ProcessRingsKeepZero
import Kernel.Proofs.SysTransitionReadPhys
import Kernel.Proofs.SysTransitionReadParkTyped
import Kernel.Proofs.ScheduleRunFrame

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

theorem phys0_scratch_away {i : Nat} (hi : i < 4096) (j : Nat) (hj : j < 1) :
    ¬ SlotModel.SysTransition.PhysKeep0 (scratch i + BitVec.ofNat 64 j) := by
  have e1 : (scratch i).toNat = 0x629980 + i := by
    unfold scratch
    exact buf_nat hi
  have e2 := addr_sum (scratch i) j (by omega)
  exact SlotModel.SysTransition.PhysKeep0.not_buffer (by omega) (by omega)

end Kernel.Proofs.Direct.PrepCopy.Pipe

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open Lean Elab Command
set_option autoImplicit false

private def keepMap : List (Name × Name) :=
  [(``ParkKeep,``PhysKeep0),(``park_kstack,``phys0_kstack),(``frame_away,``phys0_frame_away),
   (``PrepCopy.Pipe.scratch_away,``PrepCopy.Pipe.phys0_scratch_away)]

private def physTarget (n : Name) : Name :=
  `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0 ++ n

private def mapConst (env : Environment) (n : Name) : Option Name :=
  match keepMap.find? (·.1 == n) with
  | some (_,m) => some m
  | none =>
    if (``ParkKeep).isPrefixOf n && n != ``ParkKeep then
      let m := n.replacePrefix ``ParkKeep ``PhysKeep0
      if env.contains m then some m else none
    else if env.contains (physTarget n) then some (physTarget n) else none

private def needs (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => (mapConst env n).isSome

private def swap (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (mapConst env n).map fun m => .const m us
    | _ => none

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private partial def visit (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (mapConst env n).isSome then return
  match env.find? n with
  | some (.thmInfo d) =>
    for c in d.type.getUsedConstants do
      if inScope c then visit c
    unless needs (← getEnv) d.type do return
    for c in d.value.getUsedConstants do
      if inScope c then visit c
    let env ← getEnv
    let name := physTarget n
    let type := swap env d.type
    let value := swap env d.value
    try
      addDecl (.thmDecl { name, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "Slot-zero keep recheck failed for {n}\n{ex.toMessageData}"
  | some (.defnInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then visit c
    let env ← getEnv
    unless needs env d.type || needs env d.value do return
    let name := physTarget n
    let type := swap env d.type
    let value := swap env d.value
    try
      addDecl (.defnDecl { name, type, value, levelParams := d.levelParams, hints := d.hints, safety := d.safety })
    catch ex =>
      throwError "Slot-zero keep recheck failed for {n}\n{ex.toMessageData}"
  | _ => return

elab "keep0_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| liftCoreM ((visit n).run {})
  unless (← getEnv).contains (physTarget n) do
    throwError "No slot-zero keep form produced for {n} (its statement does not mention ParkKeep)"

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep0)
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.SysRead.stack_away
    {s : Addr} (st : Stack s) (i : Nat) (hi : i < 8) :
    ¬ PhysKeep0 (s - 8 + BitVec.ofNat 64 i) := by
  have e1 : (s-8).toNat = s.toNat-8 := st.sub_nat 8 (by decide)
  have lo := st.lo
  have hi := st.hi
  have e2 := addr_sum (s-8) i (by omega)
  intro hp
  have := hp.bounds
  omega

end Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf delta)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep0 phys0_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Secure

variable {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s : Addr}

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.copyTP
    (hw : valid w) (Ci : C → i ≠ 0) (file : Bool) (st : Stack s) (ctx : Resident m i)
    (va len : Addr) (size : len.toNat ≤ 4096) :
    ∃ n, ∀ {x : View}, x.pc = copyPC file → Source m i s va len x →
      HighCert.ATrackTP w C PhysKeep0 (fun _ => False) (UserCopy.Bulk.slotStores true i) n x
        (Copied file i s va len x) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw m true i va len
  refine ⟨1+(n+tests file),?_⟩
  intro x pc src
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send st pc src.sp) phys0_kstack) ?_
  intro u c
  have arg : Direct.UserCopy.Bulk.user (!true) u = buf :=
    (c.regs 2 (by decide) (by decide)).trans src.src
  have low := src.low st ctx c size
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.journal_outside
    (run (q := buf) (src.request st ctx c) (fun _ _ => by rw [arg]; exact low.buffers _ true)
      (fun _ _ => low.journal fun write _ _ hit => ⟨write,hit⟩) Ci
      (fun _ j hj => SysTransition.low_private (by
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys0_kstack (fun p hp => by have := hp.bounds; omega)
      (fun j hj => SysTransition.PhysKeep0.not_buf (by omega)) (fun _ _ => low.offKey hw))) ?_
  intro v r
  refine (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy (file := file) r.pc)
    phys0_kstack).weaken ?_
  intro y t
  exact ⟨u,v,c,r,t⟩

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
keep0_read SlotModel.SysRead.Secure.sys_readTameP
end Kernel.Proofs.Direct.SlotModel.SysTransition
