import Kernel.Proofs.SysCallAdminXStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.NicAdmin.Submit (Start Tail patch_frame)
open Kernel.Proofs.Direct.NanoTime (mhz)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

def AdminSplit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (bb : PlatformState)
    (c : DestroyCommand) (r : Nat) (live : List RxCompletion) (h k : Nat) (b0 : PlatformState)
    (fin : Nat) (d : PlatformState) : Prop :=
  ∃ l c3 j y, Span e sig (PreTick w e sig h) k b0 l c3 ∧ c3.cpu.RIP = 0x209e14 ∧
    Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb c r live l c3 ∧
    NetRun.Destroy.Bytes c c3.cpu.external ∧
    (NicBar.Source.reg 0).value (view c3) = BitVec.ofNat 32 (c.index + 1) ∧
    DmaRun.Marker c.index c3.cpu.external ∧
    NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 l c3 j y ∧
    DmaRun.Bell w e sig 0x209e16 Reg.aqDb 0 l c3 j y ∧
    (∃ i, l ≤ i ∧ j = i+1 ∧
      Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig bb) (obsWith e sig bb) i c.index) ∧
    DmaRun.History (traceWith e sig bb) (obsWith e sig bb) j ∧
    NetRun.Destroy.NoUserReply (traceWith e sig bb) (obsWith e sig bb) j ∧
    c3.nic.dev.adminHead ≤ y.nic.dev.adminHead ∧ RunService.Active e sig bb r live j y ∧
    (∀ x ∈ live, Frame (RunService.Held x) c3.cpu.external y.cpu.external) ∧
    Span e sig (PollTick w e sig) j y fin d

section Quiet
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {h k : Nat}
  {a c : PlatformState} {o : StepObs}

theorem PreTick.quiet (s : PreTick w e sig h k a c o) : o.mmioWrites = [] := by
  rcases s with s | s | s
  · exact s.1.1.kernel.live.quiet.2.2
  · exact s.secure.live.quiet.2.2
  · exact s.1.1.kernel.live.quiet.2.2

theorem PollTick.quiet (s : PollTick w e sig k a c o) : o.mmioWrites = [] := by
  rcases s with s | ⟨p,_,_,_⟩ | ⟨pc,op,s,hx,_,mx,_⟩
  · exact s.1.1.kernel.live.quiet.2.2
  · exact (HighCert.KernelSecure.pause (D := fun _ => False) (J := fun _ _ => False) p).live.quiet.2.2
  · exact (Kernel.Proofs.Direct.SlotModel.NetRow.RxTrack.sample s hx mx).guarded.empty

theorem PreTick.acqSafe (hw : valid w) (s : PreTick w e sig h k a c o) :
    RunService.AcqSafe e sig k a c o := by
  rcases s with s | s | s
  · have g := (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := a) hw s).2
    exact g.cpu.acq g.empty
  · refine ⟨fun _ hit => by rw [s.secure.live.quiet.2.2] at hit; contradiction,?_⟩
    refine RunService.cpu_frame s.1.1.1.replays fun q v mem hq => ?_
    change 0x1602000 ≤ q.toNat ∧ q.toNat < 0x1602800 at hq
    have aq := s.1.1.1.trace.journal mem (fun ws => by have := ws.bounds; omega)
      (fun nmi => by rw [InterruptFrame.inside] at nmi; omega)
    have := aqSlot_nat h
    have := Nat.mod_lt h (show 32 > 0 by decide)
    unfold AqLog AqByte Window at aq
    omega
  · have g := (RunGuardCold.Altered.Step.ofAvoid s.1 tailRoles).guarded hw
    exact g.cpu.acq g.empty

theorem PreTick.beforeBell (s : PreTick w e sig h k a c o) :
    Kernel.Proofs.Direct.NetRun.DenialVisit.BeforeAdminBell w e sig k a c o := by
  rcases s with s | s | s
  · exact .inl ⟨_,s⟩
  · exact .inr ⟨_,s.secure⟩
  · exact .inl ⟨_,s⟩

theorem markerAt {bb b0 c3 : PlatformState} {l m r : Nat} {cmd : DestroyCommand}
    {live : List RxCompletion}
    (cut : Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb cmd r live k b0)
    (span : Span e sig (PreTick w e sig h) k b0 l c3) (mk : DmaRun.Marker m b0.cpu.external) :
    DmaRun.Marker m c3.cpu.external := by
  have out := span.fold (fun i z =>
      Kernel.Proofs.Direct.NetRun.DenialVisit.AdminCut w e sig bb cmd r live i z ∧
        DmaRun.Marker m z.cpu.external) ⟨cut,mk⟩ (by
    rintro _ x _ _ ⟨atX,old⟩ edge tick
    have before := PreTick.beforeBell tick
    refine ⟨atX.advance edge before,?_⟩
    obtain ⟨events,u,ret,fr⟩ := PreTick.acqSafe atX.boot.1 tick
    obtain ⟨t,bus,_⟩ := retired_iff.mp edge
    have targets := atX.active.targets edge bus (atX.preserves before)
    rw [Option.some.inj (bus.ram.symm.trans ret)] at targets
    have step := DmaRun.acq_edge atX.active.scheduled.dma edge ret events targets
    have empty : x.nic.dev.ctrl.adminTail = none := by
      rw [← atX.active.scheduled.actual]
      exact atX.idle.empty
    exact old.frame (fr.trans (step.idle empty).2))
  exact out.2

theorem PollTick.guarded (hw : valid w) (edge : Edge e sig k a c o) (s : PollTick w e sig k a c o) :
    RunService.GuardedCpu w e sig k a c o := by
  rcases s with s | ⟨p,skip,_,_⟩ | ⟨pc,op,s,hx,_,mx,_⟩
  · exact (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.checked (b := a) hw s).2
  · exact (Kernel.Proofs.Direct.SlotModel.NetRow.RxTrack.pause hw edge p skip).guarded
  · exact (Kernel.Proofs.Direct.SlotModel.NetRow.RxTrack.sample s hx mx).guarded

end Quiet

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
