import Kernel.Proofs.ServiceBootRead
import Kernel.Proofs.NicBarInit
import Kernel.Proofs.NicAdminReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {cfg : Ena.Config} {m : Ram} {r : ResetPhase}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b c : PlatformState} {o : StepObs} {pc next base : Addr} {reg : BitVec 5}
  {off : Nat} {v : BitVec 32} {src : NicBar.Source}

def Silent : Check := fun _ a b o => RunMac.Silent a b o

def Protected (w : InitialWorld) (p : Addr) := Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

omit [Kernel.Proofs.NetworkConfig] in
theorem response_writable (dma : cfg.dma = c6iMetalLayout.nicDma) (p : Addr)
    (area : responseArea p) : cfg.writable p := by
  rcases area with data | ptr
  · left
    rw [dma]
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold Window at data
    omega
  · right
    unfold Ena.Config.bar0Range
    rw [bar_base]
    change 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000
    unfold responsePtr Window at ptr
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem silent_raise (s : Option AsyncSignal) (h : RunMac.Silent (raiseSignal s b) c o) :
    RunMac.Silent b c o :=
  ⟨h.tx,h.rx,h.bar,by rw [← (raised_fields s b).1]; exact h.before,h.after⟩

theorem ResetPhase.quiet_span (dev : b.nic.dev = r.device)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (NicExec.Quiet w e sig) i b j c) :
    c.nic.dev = r.device ∧ c.nic.cfg = b.nic.cfg ∧
    Frame responseArea b.cpu.external c.cpu.external ∧ Span e sig Silent i b j c := by
  refine path.fold (fun k a => a.nic.dev = r.device ∧ a.nic.cfg = b.nic.cfg ∧
    Frame responseArea b.cpu.external a.cpu.external ∧ Span e sig Silent i b k a)
    ⟨dev,rfl,.refl _,.zero _ _⟩ ?_
  rintro k x y obs ⟨idle,eq,fr,hist⟩ edge h
  obtain ⟨m,mem,cpu⟩ := h.retired
  have step := ResetPhase.idle_step (r := r) edge mem
    (by rw [(raised_fields (sig k) x).1,idle]) h.tracked.quiet.2.2
  have valid : x.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [eq,dma]
  exact ⟨step.1,h.tracked.cfg.trans eq,
    fr.trans ((cpu.mono (response_writable valid)).trans step.2.1),
    hist.snoc edge (silent_raise _ step.2.2.1)⟩

theorem bar_frame (out : NicBar.Result w e sig next off src i b j c) :
    Frame (Protected w) b.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,fr,_,ret⟩ := out.last
  exact (fr.mono fun _ h => h.1).trans (ret.frame.mono fun _ h => h.2)

private theorem write_ptr (out : NicBar.Result w e sig next off (.imm v) i b j c)
    (dev : b.nic.dev = ResetPhase.resetting.device)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bound : off + 4 ≤ barSize)
    (sep : ∀ k ∈ triggers, off + 4 ≤ k ∨ k + 4 ≤ off) :
    c.nic.dev = ResetPhase.resetting.device ∧
    Frame responseArea (NicBar.store b.cpu.external off v) c.cpu.external ∧
    Span e sig Silent i b j c := by
  obtain ⟨k,a,o,rfl,path,_,_,edge,ret⟩ := out.last
  obtain ⟨idle,_,fr,hist⟩ := ResetPhase.quiet_span dev dma
    (path.map (fun _ _ _ _ _ h => h.quiet))
  have events : o.mmioWrites = [] :=
    ret.events.trans (NicBar.events_config ret.before.precise.ready.events bound sep v)
  obtain ⟨state,mem,sil,_⟩ := ResetPhase.idle_step (r := .resetting) edge ret.ram
    (by rw [(raised_fields (sig k) a).1,idle]) events
  exact ⟨state,(fr.storeBoth (NicBar.ptr off) v).trans mem,hist.snoc edge (silent_raise _ sil)⟩

private theorem boot_ptr (out : NicBar.Result w e sig next off (.imm v) i b j c)
    (dev : b.nic.dev = ResetPhase.resetting.device) (bound : off + 4 ≤ barSize)
    (sep : ∀ k ∈ triggers, off + 4 ≤ k ∨ k + 4 ≤ off) :
    Span e sig (RunIngress.BootCheck e sig) i b j c := by
  obtain ⟨_,_,o,rfl,path,_,_,edge,ret⟩ := out.last
  obtain ⟨before,same⟩ := RunIngress.BootCheck.passive path (by rw [dev]; rfl)
    (fun irq => irq.tracked.quiet.2.2)
  have events : o.mmioWrites = [] :=
    ret.events.trans (NicBar.events_config ret.before.precise.ready.events bound sep v)
  exact before.snoc edge (RunIngress.BootCheck.idle edge (by rw [same,dev]; rfl) events).1

structure ResetPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (phase : ResetPhase) (next : Addr) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  dev : c.nic.dev = phase.device
  address : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  frame : Frame (Protected w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

private theorem reprogram {mid : Addr} (he : EnvValid c6iMetalLayout e)
    (lo : NicBar.At pc mid reg base Reg.mmioResp (.imm 0x1600000))
    (hi : NicBar.At mid next reg base (Reg.mmioResp+4) (.imm 0))
    (h : NicBar.Ready w e b) (dev : b.nic.dev = ResetPhase.resetting.device)
    (ip : b.cpu.RIP = pc) (addr : (view b).reg reg = base) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 2 i b
      (ResetPost w e sig .resetting next i b) := by
  refine (lo.plan (i := i) (sig := sig) he h ip addr).bind (m := 1) ?_
  intro k a first
  have same : (view a).regs = (view b).regs := first.regs
  have atBase : (view a).reg reg = base := by rw [View.reg,same]; exact addr
  refine (hi.plan (i := k) (sig := sig) he first.ready first.pc atBase).weaken ?_
  intro j c second
  obtain ⟨dev₁,fr₁,path₁⟩ := write_ptr first dev h.dma (by decide) (by decide)
  obtain ⟨dev₂,fr₂,path₂⟩ := write_ptr second dev₁ first.ready.dma (by decide) (by decide)
  have boot₁ := boot_ptr first dev (by decide) (by decide)
  have boot₂ := boot_ptr second dev₁ (by decide) (by decide)
  refine ⟨second.ready,second.pc,second.regs.trans first.regs,dev₂,?_,
    (bar_frame first).trans (bar_frame second),path₁.trans path₂,boot₁.trans boot₂⟩
  have fr := (fr₁.storeBoth 0xa8000064 0#32).trans fr₂
  rw [response_ptr_frame c.nic.cfg (fr.mono fun _ hp => .inr hp)]
  exact NicBar.response_addr _ _

theorem stop_program (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = { resetting := true })
    (ip : b.cpu.RIP = 0x209454) (base : (view b).reg 3 = 0xa8000054) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 2 i b
      (ResetPost w e sig .resetting 0x209462 i b) :=
  reprogram he NicBar.ip209454 NicBar.ip20945b h dev ip base

theorem init_reset (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208d7d) (base : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 3 i b
      (ResetPost w e sig .resetting 0x208d95 i b) := by
  refine (NicBar.ip208d7d.plan (i := i) (sig := sig) he h ip base).bind (m := 2) ?_
  intro j c first
  obtain ⟨k,a,o,rfl,path,_,_,edge,ret⟩ := first.last
  obtain ⟨idle,_,_,hist⟩ := ResetPhase.quiet_span (r := .cold) dev h.dma
    (path.map (fun _ _ _ _ _ irq => irq.quiet))
  have event : o.mmioWrites = [⟨Reg.devCtl,1⟩] := ret.trigger (by decide)
  have cold : (raiseSignal (sig k) a).nic.dev = {} := by rw [(raised_fields (sig k) a).1,idle]; rfl
  obtain ⟨reset,_,sil⟩ := begin_reset edge ret.ram (by rw [cold]) event
  have before := RunIngress.BootCheck.phase (r := .cold) dev path
    (fun irq => irq.tracked.quiet.2.2)
  have check := RunIngress.BootInputsAt.begin_reset edge ret.ram (by rw [cold]) event
  have quiet : Silent k a c o := silent_raise _ (sil (by rw [cold]; exact ⟨rfl,rfl⟩))
  have same : (view c).regs = (view b).regs := first.regs
  have addr : (view c).reg 14 = 0xa8000040 := by rw [View.reg,same]; exact base
  refine (reprogram (sig := sig) (i := k+1) he NicBar.ip208d85 NicBar.ip208d8d
    first.ready reset first.pc addr).weaken ?_
  intro l d post
  exact ⟨post.ready,post.pc,post.regs.trans first.regs,post.dev,post.address,
    (bar_frame first).trans post.frame,(hist.snoc edge quiet).trans post.silent,
    (before.snoc edge check).trans post.boot⟩

theorem init_release (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = { resetting := true })
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (ip : b.cpu.RIP = 0x208dac) (base : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 1 i b
      (ResetPost w e sig .released 0x208db4 i b) := by
  refine (NicBar.ip208dac.plan (i := i) (sig := sig) he h ip base).weaken ?_
  intro j c result
  obtain ⟨k,a,o,rfl,path,_,_,edge,ret⟩ := result.last
  obtain ⟨idle,eq,fr,hist⟩ := ResetPhase.quiet_span (r := .resetting) dev h.dma
    (path.map (fun _ _ _ _ _ irq => irq.quiet))
  have event : o.mmioWrites = [⟨Reg.devCtl,0⟩] := ret.trigger (by decide)
  have before := RunIngress.BootCheck.phase (r := .resetting) dev path
    (fun irq => irq.tracked.quiet.2.2)
  have check := RunIngress.BootInputsAt.release_reset edge ret.ram
    (by rw [(raised_fields (sig k) a).1]; exact idle) event
  obtain ⟨ready,address,sil⟩ :=
    release_reset edge ret.ram (by rw [(raised_fields (sig k) a).1]; exact idle) event
  refine ⟨result.ready,result.pc,result.regs,ready.dev,?_,bar_frame result,
    hist.snoc edge (silent_raise _ sil),before.snoc edge check⟩
  rw [address,(raised_fields (sig k) a).1]
  change regWord a.nic.cfg (NicBar.store a.cpu.external Reg.devCtl 0) Reg.mmioResp 8 = _
  rw [NicBar.store_other _ _ _ (by decide) (by decide) (by decide),eq,
    response_ptr_frame b.nic.cfg (fr.mono fun _ hp => .inr hp),ptr]

end Kernel.Proofs.Direct.NicAdmin
