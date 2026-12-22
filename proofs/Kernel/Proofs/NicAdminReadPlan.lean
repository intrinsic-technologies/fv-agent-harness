import Kernel.Proofs.NicAdminResetPlan
import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.Readback

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b c : PlatformState} {o : StepObs} {pc next base : Addr} {reg : BitVec 5}
  {m : Ram} {q : Probe} {op : Form}

structure Active (q : Probe) (b : PlatformState) : Prop where
  poll : q.Poll b.nic.cfg b.nic.dev b.cpu.external
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  armed : Shadow.Rearmed b.nic.cfg b.nic.dev b.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.step (a : q.Active b) (edge : Edge e sig i b c o)
    (retired : retiredMemory e (raiseSignal (sig i) b) = some m)
    (cpu : Frame responseArea b.cpu.external m) (none : o.mmioWrites = []) :
    q.Active c ∧ (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device) ∧ Silent i b c o := by
  have raised := (raised_fields (sig i) b).1
  obtain ⟨out,keep,sil,armed⟩ := Poll.step (q := q) edge retired (by rw [raised,a.dma])
    (by rw [raised]; exact a.poll.frame cpu) none
  rw [raised] at keep
  exact ⟨⟨out,by rw [edge.timing.2.2.1,a.dma],armed⟩,keep,silent_raise _ sil⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.bootStep (a : q.Active b) (edge : Edge e sig i b c o)
    (retired : retiredMemory e (raiseSignal (sig i) b) = some m)
    (cpu : Frame responseArea b.cpu.external m) (none : o.mmioWrites = []) :
    RunIngress.BootCheck e sig i b c o :=
  RunIngress.BootInputsAt.poll (q := q) edge retired
    (by rw [(raised_fields (sig i) b).1]; exact a.poll.frame cpu) none

theorem Active.bootSpan (a : q.Active b) (path : Span e sig (NicExec.Quiet w e sig) i b j c) :
    Span e sig (RunIngress.BootCheck e sig) i b j c := by
  refine (path.fold (fun k x => q.Active x ∧ Span e sig (RunIngress.BootCheck e sig) i b k x)
    ⟨a,.zero _ _⟩ ?_).2
  rintro k x y obs ⟨pre,hist⟩ edge h
  obtain ⟨_,ret,fr⟩ := h.retired
  have cpu := fr.mono (response_writable pre.dma)
  exact ⟨(pre.step edge ret cpu h.tracked.quiet.2.2).1,
    hist.snoc edge (pre.bootStep edge ret cpu h.tracked.quiet.2.2)⟩

theorem Active.bootSample (a : q.Active b) (h : LoadWitness w e sig pc op i b c o) :
    RunIngress.BootCheck e sig i b c o :=
  a.bootStep h.edge h.retired (.refl _) h.tracked.quiet.2.2

theorem Active.quiet_span (a : q.Active b) (path : Span e sig (NicExec.Quiet w e sig) i b j c) :
    q.Active c ∧ (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device) ∧
    Span e sig Silent i b j c := by
  refine path.fold (fun k x => q.Active x ∧
    (b.nic.dev = q.phase.device → x.nic.dev = q.phase.device) ∧ Span e sig Silent i b k x)
    ⟨a,fun eq => eq,.zero _ _⟩ ?_
  rintro k x y obs ⟨pre,done,hist⟩ edge h
  obtain ⟨_,ret,fr⟩ := h.retired
  obtain ⟨post,fwd,sil⟩ := pre.step edge ret (fr.mono (response_writable pre.dma))
    h.tracked.quiet.2.2
  exact ⟨post,fun eq => fwd (done eq),hist.snoc edge sil⟩

theorem Active.sample (a : q.Active b) (h : LoadWitness w e sig pc op i b c o) :
    q.Active c ∧ (memLoad b.cpu.external 0x1600000 16 = q.id → c.nic.dev = q.phase.device) ∧
    (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device) ∧ Silent i b c o := by
  obtain ⟨post,keep,sil⟩ := a.step h.edge h.retired (.refl _) h.tracked.quiet.2.2
  exact ⟨post,fun hit => keep (a.poll.matched hit).1,keep,sil⟩

theorem Active.load (a : q.Active b) (out : LoadResult w e sig pc op i b j c) :
    q.Active c ∧ (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device) ∧
    Span e sig Silent i b j c ∧
    ∃ k x obs, q.Active x ∧ Matches (view b) (view x) ∧ LoadWitness w e sig pc op k x c obs ∧
      (memLoad x.cpu.external 0x1600000 16 = q.id → c.nic.dev = q.phase.device) := by
  obtain ⟨k,x,obs,rfl,path,mt,_,wit⟩ := out.last
  obtain ⟨pre,carry,hist⟩ := a.quiet_span (path.map (fun _ _ _ _ _ h => h.quiet))
  obtain ⟨post,hit,keep,sil⟩ := pre.sample wit
  exact ⟨post,fun eq => keep (carry eq),hist.snoc wit.edge sil,k,x,obs,pre,mt,wit,hit⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem word_bound (q : Probe) : q.word < 0xffffffff := by
  have lim : q.off ≤ 88 := by rcases q.register with h|h <;> rw [h] <;> decide
  have idbound := q.id.isLt
  unfold word
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem store_frame (m : Ram) (v : BitVec 32) :
    Frame responseArea m (NicBar.store m Reg.mmioRead v) := by
  refine Frame.afterWrite m 0xa800005c v (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  change 0xa800005c ≤ p.toNat at lo
  change p.toNat < 0xa8000060 at hi
  unfold responseArea responsePtr Window at hp
  omega

private theorem trigger_boot (h : NicBar.Retirement w e sig next Reg.mmioRead (.reg 1) i b c o)
    (dev : b.nic.dev = q.phase.device)
    (addr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (mark : q.Marker b.cpu.external) (ecx : ((view b).reg 1).setWidth 32 = BitVec.ofNat 32 q.word) :
    (q.Active c ∧ Silent i b c o) ∧ RunIngress.BootCheck e sig i b c o := by
  let v := (NicBar.Source.reg 1).value (view b)
  have limit := q.word_bound
  have sent : v.toNat.toUInt32.toNat = q.word := by
    change (((view b).reg 1).setWidth 32).toNat % 4294967296 = _
    rw [ecx,BitVec.toNat_ofNat]
    omega
  have ok : v.toNat.toUInt32 ≠ sentinel := by
    intro eq
    rw [eq] at sent
    change 4294967295 = q.word at sent
    omega
  have one : o.mmioWrites = [⟨Reg.mmioRead,v.toNat.toUInt32⟩] :=
    (h.trigger (by decide)).trans (ite_eq_right ok)
  have raised := (raised_fields (sig i) b).1
  have cpu := store_frame b.cpu.external v
  obtain ⟨post,sil,armed⟩ := start_step (q := q) h.edge h.ram
    (by rw [raised,h.before.dma]) (by rw [raised,dev])
    (by rw [raised]; exact (response_ptr_frame _ (cpu.mono fun _ hp => .inr hp)).trans addr)
    (mark.frame cpu) sent one
  refine ⟨⟨⟨post,h.ready.dma,armed⟩,silent_raise _ sil⟩,?_⟩
  exact RunIngress.BootInputsAt.issue (q := q) h.edge h.ram
    (by rw [raised,h.before.dma]) (by rw [raised,dev])
    (by rw [raised]; exact (response_ptr_frame _ (cpu.mono fun _ hp => .inr hp)).trans addr)
    (mark.frame cpu) sent one

structure Issued (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (next : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  active : q.Active c
  frame : Frame (Protected w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem issue (site : NicBar.At pc next reg base Reg.mmioRead (.reg 1))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (ip : b.cpu.RIP = pc) (atBase : (view b).reg reg = base)
    (dev : b.nic.dev = q.phase.device)
    (addr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (mark : q.Marker b.cpu.external) (ecx : ((view b).reg 1).setWidth 32 = BitVec.ofNat 32 q.word) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 1 i b (Issued w e sig q next i b) := by
  refine (site.plan (i := i) (sig := sig) he h ip atBase).weaken ?_
  intro j c out
  obtain ⟨k,x,obs,rfl,path,mt,_,edge,ret⟩ := out.last
  obtain ⟨idle,cfg,fr,hist⟩ := ResetPhase.quiet_span dev h.dma
    (path.map (fun _ _ _ _ _ irq => irq.quiet))
  have ptr : regWord x.nic.cfg x.cpu.external Reg.mmioResp 8 = 0x1600000 := by
    rw [cfg,response_ptr_frame b.nic.cfg (fr.mono fun _ hp => .inr hp),addr]
  have before := RunIngress.BootCheck.phase dev path (fun irq => irq.tracked.quiet.2.2)
  obtain ⟨⟨active,sil⟩,check⟩ := trigger_boot ret idle ptr (mark.frame fr) (by rw [View.reg,mt.regs]; exact ecx)
  exact ⟨out.ready,out.pc,out.regs,active,bar_frame out,hist.snoc edge sil,before.snoc edge check⟩

theorem status (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x209c8e) (atBase : (view b).reg 0 = 0xa800005c)
    (dev : b.nic.dev = q.phase.device)
    (addr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (mark : q.Marker b.cpu.external) (ecx : ((view b).reg 1).setWidth 32 = BitVec.ofNat 32 q.word) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 1 i b (Issued w e sig q 0x209c90 i b) :=
  issue NicBar.ip209c8e he h ip atBase dev addr mark ecx

end Kernel.Proofs.Direct.NicAdmin.Probe
