import Kernel.Proofs.ProcessPipeVectorRowsHeader
import Kernel.Proofs.ProcessPipeVectorRowsLoop

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Header
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide (Checks CheckedRows Scalar Read)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck TameKcR)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

abbrev checkFor (want : Bool) (i : Fin 16) (x : View) (wr : Bool) [Kernel.Proofs.NetworkConfig]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (a : PlatformState) : Check :=
  Checks want w e sig C J i x wr j a

variable (want : Bool) {i : Fin 16} {x : View} {wr : Bool}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {n j t u : Nat} {a b c : PlatformState} {Q : View → Prop}
  {o : StepObs}
variable [Kernel.Proofs.NetworkConfig]

theorem quiet (hw : valid w)
    (hit : CodeCheck NoDev J w e sig (TameKcR C ChildKeep.Wide.ParkKeep e sig) t a c o) :
    Checks want w e sig C J i x wr u b t a c o := by
  have kept := ChildKeep.Wide.ParkKeep.trap hit.1.1.1 hw hit.check.1.1
  have fr := ChildKeep.Wide.ParkKeep.frame kept
  have step : CheckedRows w e sig C J u b t a c o := by
    obtain ⟨⟨stores,mx⟩,reads⟩ := hit.check
    refine ⟨⟨SysTransition.CodeCheck.readRowsR hw .parked ?_,ChildRow.LocalRowEdge.frame fr⟩,
      ChildKeep.Wide.ParkKeep.headers kept⟩
    exact ⟨⟨hit.1.1,⟨fun p v mem hp => stores p v mem (.inl hp),mx⟩,reads⟩,hit.2⟩
  cases want
  · exact step
  refine ⟨step,?_⟩
  rintro s rfl rfl p changed
  exact (changed (ChildRow.quietOfFrame (s := s) (t := t) (p := p) (fr p)).cnt).elim

theorem bindSegments {R S : Resume.Post}
    (p : Resume.PlanCost e sig (Checks want w e sig C J i x wr j b) n j b R)
    (next : ∀ {l y}, R l y → ∃ m,
      Resume.PlanCost e sig (Checks want w e sig C J i x wr l y) m l y S) :
    ∃ m, Resume.PlanCost e sig (Checks want w e sig C J i x wr j b) (n+m) j b S := by
  refine RunGuardCold.Cost.bindVariable p.history ?_
  rintro l y ⟨pre,_,out⟩
  obtain ⟨m,tail⟩ := next out
  refine ⟨m,tail.map ?_⟩
  intro t a c o _ hit
  cases want
  · change CheckedRows w e sig C J l y t a c o at hit
    change Span e sig (CheckedRows w e sig C J j b) j b l y at pre
    exact ⟨⟨SegCheck.prior (pre.map fun _ _ _ _ _ h => h.1.1) hit.1.1,hit.1.2.prior pre⟩,hit.2⟩
  simp only [Checks] at pre hit ⊢
  exact ⟨⟨⟨SegCheck.prior (pre.map fun _ _ _ _ _ h => h.1.1.1) hit.1.1.1,
    hit.1.1.2.prior pre⟩,hit.1.2⟩,hit.2⟩

def InnerRead (want : Bool) : Prop :=
  ∀ {w e sig C i s ret a} {x : View} {j : Nat}, EnvValid c6iMetalLayout e → HighCert.Ready w e a →
    Trap.Segments a → (C → i ≠ 0) → SysRead.Caller s ret (view a) → SysRead.Stack s →
    SysRead.Resident a.cpu.external i → SysRead.Files w a.cpu.external →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS → Direct.FsRun.SameChannels x.ram (view a).ram →
    (view a).regs[6] = x.regs[6] →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (Checks want w e sig C (UserCopy.Bulk.slotStores true i) i x false j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

open Lean Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.VectorIO.Header
  let plans := [``Wide.copyAvoids,``Wide.copyPublic,``Wide.startTrack,``Wide.trackPlanK,
    ``Wide.stackPlanK,``Wide.innerOf,``Wide.startPlanS,``Wide.callPlanS,``Wide.innerPlanS,
    ``Wide.postPlanS,``Wide.exitPlanS,``Wide.invalidPlanS,``Wide.roundPlanS,``Wide.loopPlanS,
    ``Wide.afterCopyS,``Wide.readvTrapPlanS,``Wide.read].map fun n => (n,dst ++ n.getString!.toName)
  let changes := [(``ChildKeep.ParkKeep,``ChildKeep.Wide.ParkKeep),
    (``ChildKeep.ParkKeep.bounds,``ChildKeep.Wide.ParkKeep.bounds),
    (``ChildKeep.ParkKeep.nmi,``ChildKeep.Wide.ParkKeep.nmi),
    (``Wide.kstack,``ChildKeep.Wide.park_kstack),(``Wide.quiet,``Header.quiet),
    (``Wide.checkFor,``Header.checkFor),(``Wide.bindSegments,``Header.bindSegments),
    (``Wide.InnerRead,``Header.InnerRead),(``ProcessPipeVector.Rows.CheckedRows,``CheckedRows),
    (``ProcessPipeVector.Rows.Checks,``Checks),(``ProcessPipeVector.Rows.Scalar,``Scalar),
    (``ProcessPipeVector.Rows.Read,``Read)] ++ plans
  let swap := fun (e : Expr) => e.replace fun t =>
    match t with
    | .const n us => (changes.find? fun p => p.1 == n).map fun p => .const p.2 us
    | _ => none
  for (src,name) in plans do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing readv proof {src}"
    let type := swap d.type
    let value := swap d.value
    liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.VectorIO.Header

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
variable [Kernel.Proofs.NetworkConfig]
set_option autoImplicit false
set_option maxRecDepth 16384

theorem read {want : Bool} (scalar : Scalar want) : Read want :=
  SlotModel.VectorIO.Header.read scalar

theorem narrow {want : Bool} (run : Read want) : Rows.Read want := by
  intro w e sig C i s ret j a he call env ci ready seg tabs pool kc
  obtain ⟨n,pos,plan⟩ := run (sig := sig) (j := j) he call env ci ready seg tabs pool kc
  refine ⟨n,pos,plan.map ?_⟩
  intro t y z o _ hit
  cases want
  · change CheckedRows w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) j a t y z o at hit
    exact hit.1
  change CheckedRows w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) j a t y z o ∧ ChildVector.ReadSource i (view a) t y z o at hit
  exact ⟨hit.1.1,hit.2⟩

end Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
