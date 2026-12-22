import Kernel.Proofs.AssemblyTracePlan
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.ProcessPipeCallArguments
import Kernel.Proofs.ProcessPipeCallLive
import Kernel.Proofs.ProcessPipeVectorOrigin
import Kernel.Proofs.ProcessPipeVectorPark
import Kernel.Proofs.ProcessPipeVectorPreserve
import Kernel.Proofs.ProcessPipeVectorKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open SlotModel.Schedule (roundSlot)
open SlotModel.VectorIO.Attributed (readFrames writeFrames)
open ProcessPipeCall (selected Arguments)
open RunGuardCold (ParkHandler)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem issuePlan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {i : Slot} {k j m r : Nat} {wr : Bool}
    {C : Prop} {J : Addr → UInt8 → Prop} {R : Resume.Post}
    (sim : Refinement.Match e sig b) (hw : valid w)
    (first : FirstUser (traceWith e sig b) k) (top : Transport.initialTopology link (traceWith e sig b) k)
    (actual : Checked.Execution.traceWith e sig b r = a)
    (cov : Checked.Execution.CoveredPrefix e sig b r)
    (lo : k ≤ j) (lt : j < r) (call : Call pin (traceWith e sig b) i j)
    (number : nr (traceWith e sig b) j = scalar wr + 2)
    (away : Away (traceWith e sig b) i j r)
    (same : pid (traceWith e sig b) r i = pid (traceWith e sig b) j i)
    (endpoint : ∀ p, selected a.cpu.external i a.cpu.GPR[6] p wr →
      Transport.bootPipe link (traceWith e sig b) r p.val → Endpoint (traceWith e sig b) i j p wr)
    (plan : Resume.PlanCost e sig (CheckAt w e sig C J i (view a) wr r a) m r a R) :
    Resume.PlanCost e sig (IssuedKernel (traceWith e sig b) k j i wr) m r a R := by
  let s := traceWith e sig b
  refine (plan.onTrace (H := fun t _ => r ≤ t ∧ Away s i j t ∧ pid s t i = pid s j i)
    (Q := IssuedKernel s k j i wr) actual cov ⟨Nat.le_refl _,away,same⟩ ?_).weaken fun h => h.1
  rintro t y z o edge hit atY covered ⟨bound,gap,ident⟩
  obtain ⟨next,atZ,_⟩ := edge.actual atY covered
  have start : s t = y := (sim.state (sim.covered.mpr covered)).trans atY
  have stop : s (t+1) = z := (sim.state (sim.covered.mpr next)).trans atZ
  have step := hit.1.1.1.1
  have extend : Away s i j (t+1) := by
    intro v lower upper user
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ upper) with earlier | rfl
    · exact gap v lower earlier user
    have priv := user.1
    rw [start] at priv
    have bad := step.priv.1.symm.trans priv
    contradiction
  have kept := ProcessPipeCall.keepNonRow hw step hit.1.1.2.1.1.1
  rw [← start,← stop] at kept
  have pidEq := ProcessPipeCall.keepPid (s := s) (u := t) (t := t+1) (i := i) kept
  refine ⟨⟨?_,step.priv.1⟩,by omega,extend,pidEq.trans ident⟩
  intro p v data commit
  obtain ⟨rfl,sel⟩ := hit.2 s start stop k p v data commit
  exact ⟨rfl,⟨⟨lo,by omega⟩,call,endpoint p sel
    (allocatedAtIssue first top (by omega) bound commit),extend,ident,.inr number⟩⟩

theorem framedWithKernel (H : EntryHistory) (vectors : VectorPlans)
    (callback :
      ∀ {w e sig b k u ret idle first n flag d x t a wr},
        ParkHandler w e sig b u ret idle first n flag d x t a →
        H w e sig b d x →
        let i := roundSlot first n
        let s := traceWith e sig b
        FirstUser s k → (procWord i x.cpu.external 14).toNat = scalar wr + 2 →
        ∃ j, k ≤ j ∧ j < d ∧ Call pin s i j ∧ nr s j = scalar wr + 2 ∧
          Away s i j t ∧ Arguments s j (view a) ∧ pid s t i = pid s j i ∧
          ∀ p, selected a.cpu.external i a.cpu.GPR[6] p wr → Transport.bootPipe link s t p.val →
            Endpoint s i j p wr)
    (replay : ∀ {w e sig b}, Booted pin w e b → Refinement.Match e sig b)
    (topology : ∀ {w e sig b k}, Booted pin w e b → FirstUser (traceWith e sig b) k →
      Transport.initialTopology link (traceWith e sig b) k) : FramedWithKernel H := by
  intro w e sig b k u ret idle start n flag d x r a write h history
  dsimp only
  intro first number
  obtain ⟨j,lo,prior,call,nrEq,gap,_,same,endpoint⟩ :=
    callback (wr := write) h history first (by rw [number]; cases write <;> rfl)
  have lt : j < r := by have := h.elapsed; omega
  have sim : Refinement.Match e sig b := replay h.facts.boot
  have top := topology h.facts.boot first
  cases write
  · obtain ⟨ready,arg,env,fs,pool⟩ := SlotModel.VectorIO.ParkHandler.readvEntry h number
    obtain ⟨m,pos,plan⟩ := vectors.read (C := roundSlot start n ≠ 0) (sig := sig) (u := r)
      h.facts.boot.2.1 arg env id ready h.facts.segments fs pool (SlotModel.SysTransition.parkCode h.facts)
    refine ⟨j,m,lo,prior,nrEq,pos,issuePlan sim ready.world first top h.facts.actual h.facts.covered
      lo lt call nrEq gap same endpoint (plan.history.weaken ?_)⟩
    rintro l c ⟨path,elapsed,res,kc⟩
    have base := path.map (Q := SlotModel.VectorIO.SegCheck w e sig (roundSlot start n ≠ 0)
      (SlotModel.UserCopy.Bulk.slotStores true (roundSlot start n)) r a) fun _ _ _ _ _ hit => hit.1
    refine ⟨SlotModel.VectorIO.Attributed.readReturn h ready.world base elapsed res kc,?_⟩
    intro v guard
    exact readFrames (idle := idle) ready.world base res (guard.resolve_right (by decide))
  · obtain ⟨ready,arg,env,deep,fs,io⟩ := SlotModel.VectorIO.Writev.ParkHandler.writevEntry h number
    obtain ⟨m,pos,plan⟩ := vectors.write (C := roundSlot start n ≠ 0) (sig := sig) (u := r)
      h.facts.boot.2.1 arg env deep id ready h.facts.segments fs io (SlotModel.SysTransition.parkCode h.facts)
    refine ⟨j,m,lo,prior,nrEq,pos,issuePlan sim ready.world first top h.facts.actual h.facts.covered
      lo lt call nrEq gap same endpoint (plan.history.weaken ?_)⟩
    rintro l c ⟨path,elapsed,res,kc⟩
    have base := path.map (Q := SlotModel.VectorIO.SegCheck w e sig (roundSlot start n ≠ 0)
      (SlotModel.HighCopy.PoolLog w) r a) fun _ _ _ _ _ hit => hit.1
    refine ⟨SlotModel.VectorIO.Attributed.writeReturn h ready.world base elapsed res kc,?_⟩
    exact fun v _ => writeFrames (idle := idle) ready.world base res v

end Kernel.Proofs.Direct.ProcessPipeVector
