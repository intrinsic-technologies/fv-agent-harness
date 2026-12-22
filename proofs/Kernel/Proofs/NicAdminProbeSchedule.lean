import Kernel.Proofs.NicAdminReady
import Kernel.Proofs.NicAdminProbeSetup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ReadCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => NicExec.Guarded w e sig i b c o ∨ FlowCert.Guarded w e sig i b c o ∨
    LoadCheck w e sig i b c o ∨ NicBar.Checked w e sig i b c o

namespace Probe

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {b c : PlatformState} {next : Addr} {tag : Fin 32}
  {r : ResetPhase} {q : Probe} {m : Ram} {y : View}

def setupPhase (w : InitialWorld) (r : ResetPhase) : FlowCert.Phase w where
  pre b := b.nic.dev = r.device
  kept p := Resume.StableByte w p ∨ responseArea p
  scratch := by
    rintro p (stable|area)
    · exact stable.1
    · rw [InterruptFrame.inside]
      unfold responseArea responsePtr Window at area
      omega
  raise := by
    intro b pre s
    rw [(raised_fields s b).1,pre]
  tick := by
    intro e b t c o pre bus svc _
    obtain ⟨dev,fr,_⟩ := ResetPhase.idle_step svc.exactStep bus.ram pre svc.quiet.2.2
    exact ⟨dev,fun p hp => hp.elim (fun h => svc.frame _ h.2) (fr p)⟩

theorem setup_silent (dev : b.nic.dev = r.device)
    (path : Span e sig (FlowCert.Tracked w e sig) i b j c) : Span e sig Silent i b j c := by
  suffices c.nic.dev = r.device ∧ Span e sig Silent i b j c from this.2
  refine path.fold (fun k x => x.nic.dev = r.device ∧ Span e sig Silent i b k x)
    ⟨dev,.zero _ _⟩ ?_
  rintro k x z obs ⟨h,hist⟩ edge chk
  obtain ⟨_,bus,_,_⟩ := retired_iff.mp edge
  obtain ⟨idle,_,quiet,_⟩ := ResetPhase.idle_step (r := r) edge bus.ram
    (by rw [(raised_fields (sig k) x).1,h]) chk.live.quiet.2.2
  exact ⟨idle,hist.snoc edge (silent_raise _ quiet)⟩

def OutsideStores (p : Addr) := ¬ Window 0x62a9e2 2 p ∧ ¬ Window 0x1600000 2 p

omit [Kernel.Proofs.NetworkConfig] in
theorem marked_frame (m : Ram) (id : BitVec 16) : Frame OutsideStores m (marked m id) := by
  unfold marked
  refine Frame.afterWrite _ _ _ ?_ (by decide) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)

def Kept (w : InitialWorld) (p : Addr) := Protected w p ∧ ¬ Window 0x62a9e2 2 p

structure AtTrigger (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (next : Addr) (tag : Fin 32) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  id : c.cpu.GPR[tag.val].setWidth 16 = q.id
  ecx : c.cpu.GPR[1].setWidth 32 = BitVec.ofNat 32 q.word
  regs : KeepsRegs [0,1,2,tag.val] b.cpu.GPR c.cpu.GPR
  dev : c.nic.dev = q.phase.device
  ptr : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  mark : q.Marker c.cpu.external
  frame : Frame (Kept w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem prepare (h : NicBar.Ready w e b) (idle : b.nic.dev = q.phase.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (path : Span e sig (FlowCert.Tracked w e sig) i b j c)
    (live : Live.Ready w e c) (dev : c.nic.dev = q.phase.device)
    (back : FlowCert.DmaBacked c.cpu.external)
    (done : Prepared q next tag (view b) y) (mt : Matches y (view c))
    (mem : Frame (setupPhase w q.phase).kept y.ram c.cpu.external) :
    AtTrigger w e sig q next tag i b j c := by
  have fr : Frame OutsideStores b.cpu.external y.ram := by
    rw [done.ram]
    exact marked_frame _ _
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine (fr.mono ?_).trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
    intro p hp
    unfold BootPT.area at hp
    unfold OutsideStores Window
    omega
  have kept : Frame responseArea y.ram c.cpu.external := mem.mono fun _ hp => .inr hp
  have address : Frame responsePtr b.cpu.external c.cpu.external := by
    refine (fr.mono ?_).trans (kept.mono fun _ hp => .inr hp)
    intro p hp
    unfold responsePtr Window at hp
    unfold OutsideStores Window
    omega
  have regs : c.cpu.GPR = y.regs := mt.regs
  have cfg := path.fold (fun _ x => x.nic.cfg = b.nic.cfg) rfl
    (fun _ _ _ _ prev _ chk => chk.live.cfg.trans prev)
  refine ⟨ready_flow h live path back tables,mt.pc.trans done.pc,by rw [regs,done.id],
    by rw [regs,done.ecx],by rw [regs]; exact done.regs,dev,?_,?_,?_,setup_silent idle path,
    RunIngress.BootCheck.phase idle path (fun chk => chk.live.quiet.2.2)⟩
  · rw [cfg,response_ptr_frame _ address,ptr]
  · apply Marker.frame _ kept
    rw [done.ram]
    exact marker_store _ _
  · refine (fr.mono ?_).trans (mem.mono fun _ hp => .inl hp.1.1)
    intro p hp
    refine ⟨hp.2,?_⟩
    intro inside
    apply hp.1.2
    left
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold Window at inside
    omega

structure Sent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (next : Addr) (tag : Fin 32) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  id : c.cpu.GPR[tag.val].setWidth 16 = q.id
  regs : KeepsRegs [0,1,2,tag.val] b.cpu.GPR c.cpu.GPR
  active : q.Active c
  frame : Frame (Kept w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem AtTrigger.sent {k : Nat} {a : PlatformState} {pc : Addr}
    (pre : AtTrigger w e sig q pc tag i b k a) (out : Issued w e sig q next k a j c) :
    Sent w e sig q next tag i b j c :=
  ⟨out.ready,out.pc,by rw [out.regs,pre.id],by rw [out.regs]; exact pre.regs,out.active,
    pre.frame.trans (out.frame.mono fun _ hp => hp.1),pre.silent.trans out.silent,pre.boot.trans out.boot⟩

theorem send_status (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = 0x209c60)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (ReadCheck w e sig) 10 i b
      (Sent w e sig (requestStatus r b.cpu.external) 0x209c90 3 i b) := by
  have path := FlowCert.followGuard (i := i) (sig := sig) (setupPhase w r) he
    h.toReady idle h.dmaBacked (setup_status (x := view b) r ip)
  refine (path.history.map (Q := ReadCheck w e sig)
    (fun _ _ _ _ _ chk => .inr (.inl chk))).bind (m := 1) ?_
  rintro k a ⟨span,_,live,dev,back,y,⟨done,ax⟩,mt,mem⟩
  have pre := prepare (q := requestStatus r b.cpu.external) h idle ptr (span.map (fun _ _ _ _ _ chk => chk.1))
    live dev back done mt mem
  have reg : (view a).reg 0 = 0xa800005c := by rw [View.reg,mt.regs]; exact ax
  have issue := status (q := requestStatus r b.cpu.external) (sig := sig) (i := k) he pre.ready pre.pc reg pre.dev pre.ptr pre.mark pre.ecx
  exact (issue.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inr (.inr (.inr chk)))).weaken
    fun out => pre.sent out

end Probe
end Kernel.Proofs.Direct.NicAdmin
