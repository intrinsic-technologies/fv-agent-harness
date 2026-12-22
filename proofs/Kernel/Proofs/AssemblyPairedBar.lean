import Kernel.Proofs.IngressRunBar
import Kernel.Proofs.IngressRunSwitch
import Kernel.Proofs.NicBarSlotPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b a x y c : PlatformState} {k : Nat} {o : StepObs} {I : Invariant} {t u : BusCpu}
  {pc next : Addr} {off : Nat} {src : BitVec 3} {r : BitVec 5}

theorem slotBarIssue (site : NicBar.SlotSite pc next r off src)
    (h : NicBar.SlotReady w e a) (clear : ¬ Resume.Pending a)
    (ip : a.cpu.RIP = pc) (reg : (view a).reg r = NicBar.ptr off) (bus : BusStep e a t) :
    PublicIssue e a t := by
  letI : Bindings := bindAt e a
  let s := input e a
  have cpu := h.live.cpuInput clear
  intro m status same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have frame : Frame Support s.external.ram other.ram :=
    fun p hp => same p (support_public _ hp)
  have tables := frame.mono (Q := BootPT.area) fun _ hp => .inr (.inl hp)
  have mem : NicBar.Backed other.ram := by
    intro p lo hi
    have eq : peek other.ram p = peek a.cpu.external p := same p (above_public (by omega))
    rw [eq]
    exact h.mem p lo hi
  obtain ⟨l,hl,bl,rl⟩ := site.raw cpu h.maps.mapping h.mem ip reg
  have eq := RunSecurity.bus_unique bus (show BusStep e a l from hl)
  subst t
  obtain ⟨v,hv,bv,rv⟩ := site.raw (SlotModel.CpuInput.alternate cpu other frame)
    (h.maps.frame tables).mapping mem ip reg
  have left := site.bus rl
  have right := site.bus rv
  rw [NicBar.Source.alternate] at right
  rw [NicBar.effect_alternate] at rv
  have ram : Frame (fun p => ¬ Excluded p) s.external.ram other.ram := same
  refine ⟨v,hv,⟨rl.full rv (bl.trans bv.symm),?_,?_⟩,?_,?_⟩
  · rw [left,right]; rfl
  · rw [left,right]
    exact fun p hp => (ram.storeBoth (NicBar.ptr off)
      ((NicBar.Source.reg src).value (project s)) p hp).symm
  · rw [right]
    exact barKeep site.word _ _
  · rw [left,right]; rfl

theorem Context.slotBarEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (ret : NicBar.SlotRetirement w e sig next off src k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  obtain ⟨q,r,site,ip,reg⟩ := ret.site
  obtain ⟨v,issue,_⟩ := ret.bus
  have h := ret.before.raise (sig k)
  refine ctx.publicEffects pre issue.step (slotBarIssue site h ret.clear ?_ ?_ issue.step)
    (issue.readySlot h).live.free ?_ left right
  · exact (raised_fields (sig k) x).2.2.2.2.2.1.trans ip
  · rw [view_raise]; exact reg
  · rw [issue.ram]
    exact barKeep site.word _ _

end Kernel.Proofs.Direct.RunIngress
