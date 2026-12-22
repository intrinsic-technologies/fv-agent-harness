import Kernel.Proofs.NicExecResponse
import Kernel.Proofs.NicAdminResetPlan
import Kernel.Proofs.NicAdminReady
import Kernel.Proofs.FlowCertGuardCalls
import Kernel.Proofs.FlowCertScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a b c d : PlatformState}
  {i j k l : Nat} {m n : Ram}

theorem readyAfter (h : NicBar.Ready w e b) (path : Span e sig (Quiet w e sig) i b j c)
    (live : Live.Ready w e c) (tables : Frame BootPT.area b.cpu.external c.cpu.external) :
    NicBar.Ready w e c :=
  ⟨live,(cr3Through path).trans h.root,h.boot.frame tables,h.slots.frame tables,
    h.backed.through h.cpu.world path (fun _ _ _ _ q => q.tracked),
    dmaThrough path h.dma h.dmaBacked⟩

theorem clearedReady (h : NicBar.Ready w e b) (path : Span e sig (FlowCert.Guarded w e sig) i b j c)
    (out : FlowCert.Cleared w e b c) : NicBar.Ready w e c := by
  have root : c.cpu.CR3 = b.cpu.CR3 :=
    path.fold (fun _ x => x.cpu.CR3 = b.cpu.CR3) rfl
      (fun _ _ _ _ prev edge q => (NicAdmin.flow_cpu edge q.1).1.trans prev)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply out.stable.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Direct.Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  exact ⟨out.live,root.trans h.root,h.boot.frame tables,h.slots.frame tables,
    h.backed.through h.cpu.world path (fun _ _ _ _ q => q.1.live),out.backed⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem adminFrame (m : Ram) :
    Frame (fun p => ¬ Window 0xa8000000 8192 p) m (NicBar.programAdmin m) := by
  change Frame _ m (memStore (memStore (memStore (memStore (memStore (memStore (memStore
    m 0xa800004c 1#32) 0xa8000010 0x1601000#32) 0xa8000014 0#32)
    0xa8000018 0x400020#32) 0xa8000020 0x1602000#32) 0xa8000024 0#32)
    0xa8000028 0x400020#32)
  direct_frame []

def AdminOutside (w : InitialWorld) (p : Addr) :=
  NicAdmin.Protected w p ∧ ¬ Window 0x123fe80 16 p ∧ ¬ Window 0x123ff18 64 p

def AdminCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y o => FlowCert.Guarded w e sig t x y o ∨ NicBar.Checked w e sig t x y o ∨
    Guarded w e sig t x y o

structure AdminHistory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (k : Nat) (a : PlatformState) (l : Nat) (d : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  zero : Span e sig (FlowCert.Guarded w e sig) i b k a
  cleared : FlowCert.Cleared w e b a
  bar : Span e sig (NicBar.Checked w e sig) k a l d
  programmed : NicBar.Programmed w e a 0x208e20 (NicBar.programAdmin a.cpu.external) l d
  call : Span e sig (Guarded w e sig) l d j c
  entry : FlowCert.AttributeEntry w e d c

structure AdminStart (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  device : DmaCold.Ready c
  pc : c.cpu.RIP = 0x2098a0
  base : c.cpu.GPR[14] = 0xa8000040
  regs : KeepsRegs [0,1,3,4,6,7] b.cpu.GPR c.cpu.GPR
  admin : NicBar.AdminRegs c.nic.cfg c.cpu.external
  response : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  pages : FlowCert.initialized 32 c.cpu.external
  frame : Frame (AdminOutside w) b.cpu.external c.cpu.external
  history : ∃ k a l d, AdminHistory w e sig i b k a l d j c

namespace AdminHistory
variable (h : AdminHistory w e sig i b k a l d j c)
include h

theorem frame (hw : valid w) : Frame (AdminOutside w) b.cpu.external c.cpu.external := by
  refine Frame.trans (h.cleared.stable.mono fun _ hp => ⟨hp.1.1,hp.2.1⟩) ?_
  refine Frame.trans ((adminFrame _).mono ?_) ?_
  · intro p hp inside
    apply hp.1.2
    right
    rw [nic_addr hw]
    exact inside
  refine Frame.trans (h.programmed.frame.mono fun _ hp => hp.1.1.1) (h.entry.frame.mono ?_)
  intro p hp
  refine ⟨hp.1.1,hp.2.2,?_⟩
  have away := hp.2.1
  unfold Window at *
  omega

theorem configured :
    DmaCold.Ready d := by
  have dev : d.nic.dev = DmaCold.device := by rw [h.programmed.nic,h.cleared.ready.dev]
  exact ⟨dev,by rw [dev]; exact DmaCold.armed_iff.mpr h.programmed.standby.armed⟩

theorem pages (mem : Frame d.nic.cfg.writable d.cpu.external c.cpu.external) :
    FlowCert.initialized 32 c.cpu.external := by
  intro p hp
  have dma : d.nic.cfg.dma.contains p := by
    rw [h.programmed.ready.dma]
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold Window at hp
    omega
  refine (mem p (.inl dma)).trans ((h.programmed.frame p ?_).trans
    ((adminFrame _ p ?_).trans (h.cleared.pages p hp)))
  · unfold NicBar.OutsideIST
    rw [InterruptFrame.inside]
    unfold Window at hp
    omega
  · unfold Window at *
    omega

theorem regs : KeepsRegs [0,1,3,4,6,7] b.cpu.GPR c.cpu.GPR := by
  intro idx lt ne
  rw [h.entry.regs idx lt (by simp at ne ⊢; omega),h.programmed.regs]
  exact h.cleared.regs idx lt (by simp at ne ⊢; omega)

theorem finish (base : b.cpu.GPR[14] = 0xa8000040)
    (regs : NicBar.AdminRegs d.nic.cfg d.cpu.external)
    (response : regWord d.nic.cfg d.cpu.external Reg.mmioResp 8 = 0x1600000) :
    AdminStart w e sig i b j c := by
  have path : Span e sig (Quiet w e sig) l d j c := h.call.map fun _ _ _ _ _ q => q.1
  obtain ⟨reset,cfg,mem⟩ := resetThrough path h.configured
  have tables : Frame BootPT.area d.cpu.external c.cpu.external := by
    apply h.entry.frame.mono
    intro p hp
    refine ⟨Inputs.stable h.entry.live.cpu.world (Direct.Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold FlowCert.attributeOutside Window
    omega
  refine ⟨readyAfter h.programmed.ready path h.entry.live tables,reset,h.entry.pc,
    (h.regs 14 (by decide) (by decide)).trans base,h.regs,?_,?_,h.pages mem,
    h.frame h.entry.live.cpu.world,k,a,l,d,h⟩
  · rw [cfg]
    exact regs.frame (mem.mono fun _ hp => .inr hp.1)
  · rw [cfg]
    exact (DmaCold.reg_frame (cfg := d.nic.cfg) (mem.mono fun _ hp => .inr hp) Reg.mmioResp 8 (by decide)).trans response

end AdminHistory

end Kernel.Proofs.Direct.NicExec
