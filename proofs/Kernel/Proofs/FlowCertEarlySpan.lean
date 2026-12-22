import Kernel.Proofs.FlowCertPreAq
import Kernel.Proofs.FlowCertAdminPreserve
import Kernel.Proofs.NicAdminSample
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

structure AdminIdle (d : Ena.Device) : Prop where
  early : Early d
  head : d.adminHead < 3
  free : d.ctrl.adminTail = none
  pending : d.ctrl.pendingRx = none

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b c : PlatformState} {i j : Nat} {o : StepObs}
variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminIdle.reset : AdminIdle {resetFinished := true} :=
  ⟨after_reset,by decide,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminIdle.control (h : AdminIdle s.nic) (input : Ena.Input) :
    serviceControl s input = s := by
  exact Early.idle_control h.early h.free input

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminIdle.step (h : AdminIdle b.nic.dev) (edge : Edge e sig i b c o)
    (none : o.mmioWrites = []) : c.nic.dev = b.nic.dev := by
  obtain ⟨t,_,ret,_⟩ := cpu_retirement edge
  have outcome := after_control edge ret (by simp [none])
  dsimp only at outcome
  rw [none,List.foldl_nil,(raised_fields (sig i) b).1] at outcome
  rw [AdminIdle.control (s := beginStep b.nic.cfg b.nic.dev t.external.ram) h] at outcome
  exact (outcome ⟨h.early.tx,h.early.rx,h.early.pool,h.early.tail,h.early.pending,h.pending⟩).1

theorem AdminIdle.preAq (h : AdminIdle b.nic.dev)
    (path : Span e sig (PreAq w e sig) i b j c) :
    c.nic.dev = b.nic.dev ∧ Span e sig (RunMac.Admin e sig) i b j c := by
  refine path.fold (fun k x => x.nic.dev = b.nic.dev ∧
    Span e sig (RunMac.Admin e sig) i b k x) ⟨rfl,.zero _ _⟩ ?_
  rintro k x y obs ⟨dev,pre⟩ edge chk
  have idle : AdminIdle x.nic.dev := dev.symm ▸ h
  have none := chk.live.quiet.2.2
  exact ⟨(idle.step edge none).trans dev,pre.snoc edge
    ⟨⟨idle.head,.inl none,.inl idle.free,.inl ⟨none,by
      rw [(raised_fields (sig k) x).1]
      exact idle.free⟩⟩,ReadCheck.issued edge chk.read⟩⟩

theorem AdminIdle.quiet (h : AdminIdle b.nic.dev)
    (path : Span e sig (NicExec.Guarded w e sig) i b j c) :
    c.nic.dev = b.nic.dev ∧ Span e sig (RunMac.Admin e sig) i b j c :=
  h.preAq (w := w) (path.map fun _ _ _ _ _ chk => .inl chk)

theorem AdminIdle.through (h : AdminIdle b.nic.dev)
    (path : Span e sig (Guarded w e sig) i b j c) :
    c.nic.dev = b.nic.dev ∧ Span e sig (RunMac.Admin e sig) i b j c :=
  h.preAq (w := w) (path.map fun _ _ _ _ _ chk => .inr (.inl chk))

structure EarlySpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  cfg : c.nic.cfg = b.nic.cfg
  dev : c.nic.dev = b.nic.dev
  bar : Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external c.cpu.external
  path : Span e sig (PC.protect (Guarded w e sig)) i b j c
  admin : Span e sig (RunMac.Admin e sig) i b j c

theorem AdminIdle.record (idle : AdminIdle b.nic.dev) (pre : Service.Precise w b)
    (path : Span e sig (PC.protect (Guarded w e sig)) i b j c) :
    EarlySpan w e sig i b j c := by
  have plain := path.map (Q := Guarded w e sig) fun _ _ _ _ _ g => g.1
  obtain ⟨dev,admin⟩ := idle.through plain
  obtain ⟨cfg,fr⟩ := barThrough plain pre
  exact ⟨cfg,dev,fr,path,admin⟩

theorem EarlySpan.registers (post : EarlySpan w e sig i b j c)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external) (aenq : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    NicBar.AdminRegs c.nic.cfg c.cpu.external ∧ NicBar.AenqRegs c.nic.cfg c.cpu.external := by
  rw [post.cfg]
  exact ⟨regs.frame post.bar,aenq.frame post.bar⟩

end Kernel.Proofs.Direct.FlowCert
