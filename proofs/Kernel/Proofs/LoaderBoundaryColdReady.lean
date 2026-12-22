import Kernel.Proofs.RoleLoaderInitial
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.LoaderBoundaryDmaLaunch
import Kernel.Proofs.LoaderBoundaryLoadFrame
import Kernel.Proofs.RunServiceExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {x y : View}

def ServiceConsole (w : InitialWorld) (a : PlatformState) (x t : View) : Prop :=
  ∃ y, Launch w a x y ∧ RoleLoader.ConsoleReady w y t

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceConsole.handoff (h : ServiceConsole w a x y) :
    ∃ v, RoleLoader.Handoff v y ∧ ServiceInput y.ram := by
  obtain ⟨_,_,ready⟩ := h
  obtain ⟨v,call,_⟩ := ready.call
  exact ⟨v,call,ready.service⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Launch.workDir (pre : Launch w a x y) (dir : FsRun.WorkDir x.ram) :
    FsRun.WorkDir y.ram := by
  apply dir.frame
  apply pre.frame.mono
  intro p hp
  unfold Window at hp ⊢
  omega

theorem Joined.consoleInitial (post : Joined w e b (ServiceConsole w a (view b)) c) :
    RoleLoader.Initial w c.cpu.external ∧ ServiceInput c.cpu.external ∧
      FsRun.RuntimeTables w c.cpu.external := by
  obtain ⟨linked,_,_,⟨_,_,h⟩,mt,fr⟩ := post
  exact ⟨h.initial.stable linked.cpu.world fr,h.service.stable linked.cpu.world fr,
    h.tables.frame (mt.mem.mono fun _ hp => .inl (FsRun.Records.input hp))⟩

theorem Joined.consoleNic (post : Joined w e b (ServiceConsole w a (view b)) c) :
    Frame (Window 0x62a9c0 48) b.cpu.external c.cpu.external := by
  obtain ⟨linked,_,_,⟨_,pre,h⟩,_,fr⟩ := post
  exact (pre.nic.trans (h.frame.mono fun _ hp => .inr (.inr hp))).trans
    (fr.mono fun _ => nicRecordStable linked.cpu.world)

theorem Joined.consoleDriver (post : Joined w e b (ServiceConsole w a (view b)) c) :
    Frame RunService.DriverWord b.cpu.external c.cpu.external := by
  apply post.consoleNic.mono
  intro p hp
  have := hp.range
  unfold Window
  omega

theorem Joined.consoleParent (post : Joined w e b (ServiceConsole w a (view b)) c) :
    c.cpu.GPR[5] = 0x123ffd0 ∧ memLoad c.cpu.external 0x123ffd8 64 = 0x208037 ∧
      memLoad c.cpu.external 0x123ffd0 64 = 0x123fff0 := by
  obtain ⟨_,_,t,⟨u,pre,h⟩,mt,_⟩ := post
  have kept : Frame (Window 0x123ffd0 16) u.ram t.ram :=
    h.frame.mono fun _ hp => .inr (.inl hp)
  have parent := kept.trans (mt.stackFrame (s := 0x123ffd0) (n := 16) (by decide) (by decide))
  refine ⟨?_,(parent.load ?_).trans pre.ret,(parent.load ?_).trans pre.prev⟩
  · change (view c).regs[5] = _
    rw [mt.regs,h.bp,pre.bp]
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    unfold Window
  · change 0x123ffd8 ≤ p.toNat at lo
    change p.toNat < 0x123ffe0 at hi
    omega
  · change 0x123ffd0 ≤ p.toNat at lo
    change p.toNat < 0x123ffd8 at hi
    omega

end Kernel.Proofs.Direct.LoaderBoundary
