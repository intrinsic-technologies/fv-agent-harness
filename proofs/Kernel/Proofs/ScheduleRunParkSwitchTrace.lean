import Kernel.Proofs.PrepCleanupSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel
open SlotModel.FaultDispatch.PrepCleanup (RootRich pauseRoot)
open Registry.PC.Journal (kept_input)
open Direct.Schedule (TrapSwitchCheck TrapSwitchRet TrapSwitchReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure ParkSwitchTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Option (Fin 16)) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  root : RootRich w e sig i k a c o
  rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external
  stores : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → NmiFrameBytes awsInterruptProfile p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {ret : Addr} {o : StepObs}

theorem ParkSwitchTick.pause (pause : Trap.Interruption w e sig k a c o)
    (ctrl : RunControl a) (no : Registry.PC.skip a) (rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    ParkSwitchTick w e sig i k a c o := by
  refine ⟨⟨pauseRoot pause ctrl,no⟩,rx,pause.stable,?_⟩
  intro p v mem
  cases pause with
  | enter irq =>
    exact perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) irq.trip.delivery.stores p v mem
  | leave irq =>
    rw [irq.trip.restore.stores] at mem
    contradiction

theorem parkSwitchOne {R : Resume.Post} {n : Nat} (handler : Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b)
    (rx : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (step : ∀ {k a}, n ≤ k → Span e sig (Trap.Interruption w e sig) n b k a →
      SlotModel.Ready w e a → UserRun.TrapBacked a.cpu.external → Trap.Segments a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Trap.Caches b a → Trap.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ TrapSwitchCheck w e sig i k a c o ∧
        Frame (Resume.StableByte w) a.cpu.external c.cpu.external ∧
        storesAt e (raiseSignal (sig k) a) = [] ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (ParkSwitchTick w e sig i) 1 n b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Trap.Interruption w e sig) n b k a ∧ SlotModel.Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧ SlotModel.Kept b a ∧ SlotModel.DataKept b a ∧
        Trap.Caches b a ∧ Trap.Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    obtain ⟨c,o,edge,hp,stable,empty,post,carry⟩ := step le path ha ba sa kept data cache mt hf
      (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have frame : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
      stable.mono fun _ hit => Direct.Inputs.stable ha.world (kept_input hit)
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      RunMac.BeforeStore.high hp.replays fun _ _ mem => by rw [empty] at mem; cases mem
    refine ⟨c,o,edge,⟨⟨⟨⟨hp,fun _ => ip.symm ▸ text,ha.masked⟩,frame,before⟩,
      fun eq => no (ip.symm.trans eq)⟩,fun eq => rx (ip.symm.trans eq),stable,?_⟩,post,carry⟩
    intro p v mem
    rw [empty] at mem
    contradiction
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    exact ⟨_,c,p.trip.detour
      (ParkSwitchTick.pause (i := i) (.enter p) ctrl (fun eq => no (ip.symm.trans eq)) (fun eq => rx (ip.symm.trans eq)))
      (ParkSwitchTick.pause (i := i) (.leave p) (SlotModel.FaultDispatch.Journal.mid p)
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide))
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide))),
      ⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem parkSwitchWrite (handler : Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = Direct.Schedule.root i)
    (target : Direct.Schedule.Installed b.cpu.external i) :
    Resume.PlanCost e sig (ParkSwitchTick w e sig i) 1 k b (fun _ c => TrapSwitchRet w e i b c) := by
  refine parkSwitchOne handler h back seg (pc.symm ▸ Direct.Schedule.encoded_cr3.1)
    (fun eq => absurd (pc.symm.trans eq) (by decide))
    (fun eq => absurd (pc.symm.trans eq) (by decide)) ?_
  intro n a _ path ha ba sa keep data caches ma fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have arg : a.cpu.GPR[7] = Direct.Schedule.root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ :=
    Direct.Schedule.switch_action ha clear (ma.pc.trans pc) arg (target.kept keep)
  exact ⟨c,o,edge,.inr r,r.stable,r.control.stores,
    ⟨r.ready,r.back ba,sa.transfer r.cs r.ss,caches.trans r.caches,
    r.next,r.selected,r.regs.trans regs,r.flags.trans ma.flags,data.trans r.data,
    r.mxcsr.trans (Direct.Schedule.trap_pauses_mxcsr path),fun sys => r.system (sys.transfer keep.regs),
    fr.trans r.stable⟩,carry⟩

theorem parkSwitchRet (handler : Trap.Handler w e sig)
    (h : TrapSwitchRet w e i b a)
    (stack : Inside Direct.Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ParkSwitchTick w e sig i) 1 k a (fun _ c => TrapSwitchReturn w e i b ret c) := by
  refine parkSwitchOne handler h.ready h.back h.segments (h.next.symm ▸ Direct.Schedule.encoded_return.1)
    (fun eq => absurd (h.next.symm.trans eq) (by decide))
    (fun eq => absurd (h.next.symm.trans eq) (by decide)) ?_
  intro j y _ path hy backing sy ky dy cache my fy clear
  have pc : y.cpu.RIP = 0x2074ef := my.pc.trans h.next
  have site : Trap.Site y.cpu.RIP Form.ret := .ofSlot (pc.symm ▸ Direct.Schedule.ip2074ef)
  have mt : Trap.Matches {view b with pc := 0x2074ef} (view y) :=
    ⟨pc,my.regs.trans h.regs,my.flags.trans h.flags,
      (h.stable.trans fy).mono fun _ hp => Trap.Inputs.stable hy.world hp⟩
  have guard : Form.ret.guard {view b with pc := 0x2074ef} := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,r,post,bc,res,carry⟩ := Trap.ordinary hy backing clear site g
  rw [eq] at res
  obtain ⟨_,issue,_⟩ := r.bus
  have empty : storesAt e (raiseSignal (sig j) y) = [] := issue.log
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ky.trans r.kept
  refine ⟨c,o,edge,.inl (.inr ⟨_,r⟩),Direct.Schedule.trap_ret_stable r,empty,
    ⟨post,bc,r.segments sy,h.caches.trans (cache.trans r.caches),out.pc.trans word,
      keep.root.trans h.selected,?_,?_,out.flags,
      h.data.trans (dy.trans r.data),
      (Direct.Schedule.trap_ret_mxcsr edge r).trans ((Direct.Schedule.trap_pauses_mxcsr path).trans h.mxcsr),
      fun sys => (h.system sys).transfer keep.regs,
      h.stable.trans (fy.trans (Direct.Schedule.trap_ret_stable r))⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem parkSwitchTrace (handler : Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = Direct.Schedule.root i)
    (target : Direct.Schedule.Installed b.cpu.external i)
    (stack : Inside Direct.Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ParkSwitchTick w e sig i) 2 k b (fun _ c => TrapSwitchReturn w e i b ret c) :=
  (parkSwitchWrite (k := k) handler h back seg pc src target).bind (m := 1)
    fun mid => parkSwitchRet handler mid stack word low

end Kernel.Proofs.Direct.RunGuardCold
