import Kernel.Proofs.NanoTimeRun
import Kernel.Proofs.NanoTimeHighRequest
import Kernel.Proofs.NanoTimeStored

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c d : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k l q : Nat} {live : List Ena.RxCompletion} {h : Nat}

structure Scheduled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i j k : Nat) (u : Fin 16) (ip : Addr) (b : PlatformState)
    (q : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  state : KernelState c
  kept : Kept b c
  data : DataKept b c
  image : UserState.Image c.cpu.external
  answer : ∃ l z, l+14 ≤ q ∧
    Response (userLog e sig model i j k u (view b)) w e sig model i j k l u ip (view b) z ∧
    Stored (traceWith e sig model) j u ip z (view c)

theorem Returned.finish (r : Returned w e sig model i j k u ip b l d)
    (o : SysTransition.Origin (traceWith e sig model) j u ip (view b))
    (handler : KernelHandler w e sig) :
    Resume.PlanCost e sig (ClockStep w e sig model i j k u (view b)) 14 l d
      (Scheduled w e sig model i j k u ip b) := by
  obtain ⟨hd,sd,kd,dd,image,response⟩ := r
  have safe : HighCert.Protects w (userLog e sig model i j k u (view b)) :=
    Authorized.protect hd.world
  apply (kernelFollow (i := l) handler hd sd safe (response.schedule o)
    (.refl _) (.refl _)).history.weaken
  rintro q c ⟨_,cost,hc,sc,kc,dc,y,out,mt,fr⟩
  have post := out.transfer mt.direct fun v =>
    (out.slots v).trans (fr.mono fun p hp => (slot_outside hd.world v p hp).1)
  exact ⟨hc,sc,kd.trans kc,dd.trans dc,imageOfFrame hc.toReady image post.tables,
    l,view d,cost,response,post⟩

theorem Scheduled.clock (s : Scheduled w e sig model i j k u ip b q c) :
    ClockBase e sig model k c.cpu.external := by
  obtain ⟨_,_,_,reply,out⟩ := s.answer
  exact out.clock reply

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
