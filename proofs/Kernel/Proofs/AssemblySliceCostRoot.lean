import Kernel.Proofs.ScheduleRunExitSwitch
import Kernel.Proofs.UserFaultGuardControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState}

theorem controlledPauses {P : Check} {R : Resume.Post} (handler : Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Segments b) (text : inText b.cpu.RIP)
    (check : ∀ k a c o, Interruption w e sig k a c o → RunControl a → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (Interruption w e sig) i b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Segments a → Kept b a → DataKept b a → Caches b a → Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Interruption w e sig) i b k a ∧ Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Segments a ∧ Kept b a ∧ DataKept b a ∧ Caches b a ∧ Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    exact step le path ha ba sa kept data cache mt hf (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    exact ⟨_,c,p.trip.detour (check _ _ _ _ (.enter p) ctrl)
      (check _ _ _ _ (.leave p) (FaultDispatch.Journal.mid p)),⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.Trap

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {o : StepObs} {ret : Addr}

def RootStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Option (Fin 16)) : Check :=
  fun j a c o => TrapSwitchCheck w e sig i j a c o ∧ RunControl a

theorem controlledWrite (handler : SlotModel.Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : SlotModel.Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    Resume.PlanCost e sig (RootStep w e sig i) 1 k b (fun _ c => TrapSwitchRet w e i b c) := by
  refine SlotModel.Trap.controlledPauses handler h back seg (pc.symm ▸ encoded_cr3.1)
    (fun _ _ _ _ pause ctrl => ⟨.inl (.inl pause),ctrl⟩) ?_
  intro n a _ path ha ba sa keep data caches ma fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have arg : a.cpu.GPR[7] = root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ := switch_action ha clear (ma.pc.trans pc) arg (target.kept keep)
  exact ⟨c,o,edge,⟨.inr r,fun _ => (show a.cpu.RIP = 0x2074ec from ma.pc.trans pc).symm ▸ encoded_cr3.1,ha.masked⟩,
    ⟨r.ready,r.back ba,sa.transfer r.cs r.ss,caches.trans r.caches,
    r.next,r.selected,r.regs.trans regs,r.flags.trans ma.flags,data.trans r.data,
    r.mxcsr.trans (trap_pauses_mxcsr path),fun sys => r.system (sys.transfer keep.regs),
    fr.trans r.stable⟩,carry⟩

theorem controlledRet (handler : SlotModel.Trap.Handler w e sig)
    (h : TrapSwitchRet w e i b a)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (RootStep w e sig i) 1 k a (fun _ c => TrapSwitchReturn w e i b ret c) := by
  refine SlotModel.Trap.controlledPauses handler h.ready h.back h.segments (h.next.symm ▸ encoded_return.1)
    (fun _ _ _ _ pause ctrl => ⟨.inl (.inl pause),ctrl⟩) ?_
  intro j y _ path hy backing sy ky dy cache my fy clear
  have pc : y.cpu.RIP = 0x2074ef := my.pc.trans h.next
  have site : SlotModel.Trap.Site y.cpu.RIP Form.ret := .ofSlot (pc.symm ▸ ip2074ef)
  have mt : SlotModel.Trap.Matches {view b with pc := 0x2074ef} (view y) :=
    ⟨pc,my.regs.trans h.regs,my.flags.trans h.flags,
      (h.stable.trans fy).mono fun _ hp => SlotModel.Trap.Inputs.stable hy.world hp⟩
  have guard : Form.ret.guard {view b with pc := 0x2074ef} := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,r,post,bc,res,carry⟩ := SlotModel.Trap.ordinary hy backing clear site g
  rw [eq] at res
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ky.trans r.kept
  refine ⟨c,o,edge,⟨.inl (.inr ⟨_,r⟩),fun _ => pc.symm ▸ encoded_return.1,hy.masked⟩,
    ⟨post,bc,r.segments sy,h.caches.trans (cache.trans r.caches),out.pc.trans word,keep.root.trans h.selected,?_,?_,out.flags,
      h.data.trans (dy.trans r.data),(trap_ret_mxcsr edge r).trans ((trap_pauses_mxcsr path).trans h.mxcsr),
      fun sys => (h.system sys).transfer keep.regs,h.stable.trans (fy.trans (trap_ret_stable r))⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem controlledSwitch (handler : SlotModel.Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : SlotModel.Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (RootStep w e sig i) 2 k b (fun _ c => TrapSwitchReturn w e i b ret c) :=
  (controlledWrite (k := k) handler h back seg pc src target).bind (m := 1)
    fun mid => controlledRet handler mid stack word low

end Kernel.Proofs.Direct.Schedule
