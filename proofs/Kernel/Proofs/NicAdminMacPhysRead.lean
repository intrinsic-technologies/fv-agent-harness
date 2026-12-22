import Kernel.Proofs.ProcessPipeCallWriteSplit
import Kernel.Proofs.ProcessRingsKeepPhys
import Lean
import Kernel.Proofs.NicAdminMacPhysKeep
import Kernel.Proofs.SysTransitionPipeTame
import Kernel.Proofs.NicAdminMacWriteBody

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

theorem phys_scratch_away {i : Nat} (hi : i < 4096) (j : Nat) (hj : j < 1) :
    ¬ SlotModel.SysTransition.PhysKeep (scratch i + BitVec.ofNat 64 j) := by
  have e1 : (scratch i).toNat = 0x629980 + i := by
    unfold scratch
    exact buf_nat hi
  have e2 := addr_sum (scratch i) j (by omega)
  exact SlotModel.SysTransition.PhysKeep.not_buffer (by omega) (by omega)

end Kernel.Proofs.Direct.PrepCopy.Pipe

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open Lean Elab Command
set_option autoImplicit false

private def keepMap : List (Name × Name) :=
  [(``ParkKeep,``PhysKeep),(``park_kstack,``phys_kstack),(``frame_away,``phys_frame_away),
   (``PrepCopy.Pipe.scratch_away,``PrepCopy.Pipe.phys_scratch_away)]

private def physTarget (n : Name) : Name :=
  `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal ++ n

private def mapConst (env : Environment) (n : Name) : Option Name :=
  match keepMap.find? (·.1 == n) with
  | some (_,m) => some m
  | none =>
    if (``ParkKeep).isPrefixOf n && n != ``ParkKeep then
      let m := n.replacePrefix ``ParkKeep ``PhysKeep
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
      throwError "Physical keep recheck failed for {n}\n{ex.toMessageData}"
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
      throwError "Physical keep recheck failed for {n}\n{ex.toMessageData}"
  | _ => return

elab "keep_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| liftCoreM ((visit n).run {})
  unless (← getEnv).contains (physTarget n) do
    throwError "No physical keep form produced for {n} (its statement does not mention ParkKeep)"

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ptr ret : Addr} {x : View}
  {n : Nat} {path : Bool}

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.bufferP
    (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (start : StackCopy.SCert n x (Ready x (s+80) ret ptr (copySite path))) :
    ∃ cost, HighCert.ATrackTP w C PhysKeep (fun _ => False) (HighCopy.PoolLog w) cost x
      (BufferPost x i s ret ptr path) := by
  obtain ⟨m,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (size x)
  refine ⟨n+(3+m),?_⟩
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack start phys_kstack) ?_
  intro y r
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.toCopy r.pc r.held.sp h.area)
    phys_kstack) ?_
  rintro u rfl
  have low := h.low r
  have bound := sizeBound x
  have arg : Direct.UserCopy.Bulk.user (!false) (atCopy path s y) = kbuf := by
    simp [Direct.UserCopy.Bulk.user,atCopy]
  have proof := HighCert.ATrackTP.journal_outside (J := HighCopy.PoolLog w)
    (run (C := C) (K := PhysKeep) (D := fun _ => False) (q := kbuf) (h.request r)
      (fun _ _ => by rw [arg]; exact low.buffers _ false)
      (fun _ _ a v log => by
        simp only [Direct.UserCopy.Bulk.journal,Bool.false_eq_true,↓reduceIte] at log
        obtain ⟨j,hj,rfl,_⟩ := log
        exact .inl (low.area.byte j hj))
      Ci
      (fun _ j hj => SysTransition.low_private (by
        change (PrepCopy.Pipe.buf + bump j).toNat < 2^30
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys_kstack (fun p hp => by have := PhysKeep.bounds hp; omega)
      (fun j hj => SysTransition.PhysKeep.not_buf (show j < 4096 by omega))
      (fun _ _ => low.offKey hw))
  exact (HighCert.ATrackTP.keep proof).weaken fun _ q =>
    ⟨y,r,q.1,fun p hp => q.2 p (h.presentAt r p hp)⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
keep_read PrepCopy.Pipe.writeTameP
keep_read SlotModel.DwordCompare.Write.sys_writeSplitP
end Kernel.Proofs.Direct.SlotModel.SysTransition
