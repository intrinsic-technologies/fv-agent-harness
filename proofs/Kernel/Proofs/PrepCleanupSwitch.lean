import Kernel.Proofs.PrepCleanupFollowRich
import Kernel.Proofs.AssemblySliceCostRoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Registry.PC.Journal (kept kept_input)
open Direct.Schedule (RootStep TrapSwitchRet TrapSwitchReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev RootRich (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Option (Fin 16)) : Check :=
  Registry.PC.protect fun k a c o => RootStep w e sig i k a c o ∧
    Frame kept a.cpu.external c.cpu.external ∧ RunMac.BeforeStore e (raiseSignal (sig k) a)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b : PlatformState} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem retSafe (y : View) (q : Sample) : LoaderBoundary.Avoids kept (Form.ret.eval y q).write.journal :=
  Registry.PC.Journal.empty q

theorem richPausesAt {P : Check} {R : Resume.Post} {n : Nat} (handler : Trap.Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b)
    (check : ∀ k a c o, Trap.Interruption w e sig k a c o → RunControl a → P k a c o)
    (step : ∀ {k a}, n ≤ k → Span e sig (Trap.Interruption w e sig) n b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Trap.Segments a → SlotModel.Kept b a →
      DataKept b a → Trap.Caches b a → Trap.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (Registry.PC.protect P) 1 n b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Trap.Interruption w e sig) n b k a ∧ Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧ SlotModel.Kept b a ∧ DataKept b a ∧
        Trap.Caches b a ∧ Trap.Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    obtain ⟨c,o,edge,hp,post,carry⟩ := step le path ha ba sa kept data cache mt hf
      (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
    exact ⟨c,o,edge,⟨hp,fun eq => no (mt.pc.symm.trans eq)⟩,post,carry⟩
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    exact ⟨_,c,Registry.PC.detour p.trip (fun eq => no (ip.symm.trans eq))
      (check _ _ _ _ (.enter p) ctrl) (check _ _ _ _ (.leave p) (FaultDispatch.Journal.mid p)),
      ⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

theorem pauseRoot {k : Nat} {a c : PlatformState} {o : StepObs}
    (pause : Trap.Interruption w e sig k a c o) (ctrl : RunControl a) :
    RootStep w e sig i k a c o ∧ Frame kept a.cpu.external c.cpu.external ∧
      RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  ⟨⟨.inl (.inl pause),ctrl⟩,pauseKept pause,pause.beforeStore⟩

theorem richWrite (handler : Trap.Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = Direct.Schedule.root i)
    (target : Direct.Schedule.Installed b.cpu.external i) :
    Resume.PlanCost e sig (RootRich w e sig i) 1 k b (fun _ c => TrapSwitchRet w e i b c) := by
  refine richPausesAt handler h back seg (pc.symm ▸ Direct.Schedule.encoded_cr3.1)
    (fun eq => absurd (pc.symm.trans eq) (by decide)) (fun _ _ _ _ pause ctrl => pauseRoot pause ctrl) ?_
  intro n a _ path ha ba sa keep data caches ma fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have arg : a.cpu.GPR[7] = Direct.Schedule.root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ :=
    Direct.Schedule.switch_action ha clear (ma.pc.trans pc) arg (target.kept keep)
  have frame : Frame kept a.cpu.external c.cpu.external :=
    r.stable.mono fun _ hp => Inputs.stable ha.world (kept_input hp)
  have before : RunMac.BeforeStore e (raiseSignal (sig n) a) :=
    RunMac.BeforeStore.high r.log fun p v mem => by
      rw [r.control.stores] at mem
      cases mem
  exact ⟨c,o,edge,⟨⟨.inr r,fun _ => (show a.cpu.RIP = 0x2074ec from ma.pc.trans pc).symm ▸
      Direct.Schedule.encoded_cr3.1,ha.masked⟩,frame,before⟩,
    ⟨r.ready,r.back ba,sa.transfer r.cs r.ss,caches.trans r.caches,
    r.next,r.selected,r.regs.trans regs,r.flags.trans ma.flags,data.trans r.data,
    r.mxcsr.trans (Direct.Schedule.trap_pauses_mxcsr path),fun sys => r.system (sys.transfer keep.regs),
    fr.trans r.stable⟩,carry⟩

theorem richRet (handler : Trap.Handler w e sig)
    (h : TrapSwitchRet w e i b a)
    (stack : Inside Direct.Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (RootRich w e sig i) 1 k a (fun _ c => TrapSwitchReturn w e i b ret c) := by
  refine richPausesAt handler h.ready h.back h.segments (h.next.symm ▸ Direct.Schedule.encoded_return.1)
    (fun eq => absurd (h.next.symm.trans eq) (by decide)) (fun _ _ _ _ pause ctrl => pauseRoot pause ctrl) ?_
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
  obtain ⟨t,issue,svc⟩ := r.bus
  have files : Frame kept y.cpu.external c.cpu.external :=
    trapIssueFrame (P := kept) issue r.before.world svc (fun _ hp => kept_input hp)
      fun p v hit hp => (retSafe _ _).2 p v hit hp
  have before : RunMac.BeforeStore e (raiseSignal (sig j) y) := issue.beforeStore (retSafe _ _).1
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ky.trans r.kept
  refine ⟨c,o,edge,⟨⟨.inl (.inr ⟨_,r⟩),fun _ => pc.symm ▸ Direct.Schedule.encoded_return.1,hy.masked⟩,
      files,before⟩,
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

theorem richSwitch (handler : Trap.Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = Direct.Schedule.root i)
    (target : Direct.Schedule.Installed b.cpu.external i)
    (stack : Inside Direct.Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (RootRich w e sig i) 2 k b (fun _ c => TrapSwitchReturn w e i b ret c) :=
  (richWrite (k := k) handler h back seg pc src target).bind (m := 1)
    fun mid => richRet handler mid stack word low

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
