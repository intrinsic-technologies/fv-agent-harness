import Kernel.Proofs.ChildVectorCursor
import Kernel.Proofs.ChildVectorRows
import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.ChildDataRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (read_dword)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def AtScalar (i : Fin 16) (a : PlatformState) (t : Addr) (k : Nat) (acc : Addr)
    (x : View) : Prop :=
  ∀ z, Original i z a → ∀ p, selected16 a.cpu.external i (view a).regs[6] p true →
    ∃ pre post, Cursor i p z a t k acc x.ram pre ((x.regs[2],x.regs[1]) :: post)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : TraceStates} {a b c d : PlatformState} {u n v j k : Nat} {i p : Fin 16}
  {t sp ret acc : Addr} {x : View} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem countAt (s : TraceStates) (p : Fin 16) (j : Nat) :
    ChildData.word s p j 16 = (Pipe.count (s j).cpu.external p).toNat :=
  (read_dword _ (Pipe.countAddr p) (by rw [Pipe.count_nat]; omega)).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem AtScalar.segment (cur : AtScalar i a t k acc x) (data : ChildData.StoreData)
    (src : Write.Source w i sp ret x) (fd : x.regs[6] = (view a).regs[6])
    (channels : FsRun.SameChannels a.cpu.external x.ram)
    (orig : Original i (s j) a) (start : s u = a)
    (pipe : Write.PipePath i (sp+80) ret x p) (store : ChildData.Store s p v x i sp ret)
    (changed : ChildData.word s p (v+1) 16 ≠ ChildData.word s p v 16) :
    ChildData.word s p v 16 < ChildData.word s p (v+1) 16 ∧
    selected16 a.cpu.external i (view a).regs[6] p true ∧
    ∃ pre post, Segment s p i j u v pre post x := by
  have selected := selectedBack (x := view a) (y := x) (p := p) channels fd pipe.live
  obtain ⟨pre,post,h⟩ := cur _ orig p selected
  have out := data (s := s) (j := j) src pipe orig.tree h.reads store
  have prior : ChildData.word s p v 16 = ChildData.word s p u 16 + doneBytes pre := by
    rw [out.before,countAt s p u,start,h.count]
  refine ⟨?_,selected,pre,post,h.table,h.full,prior,out⟩
  have before := out.before
  have after := out.after
  omega

theorem AtScalar.edge {P : Check} (cur : AtScalar i a t k acc (view b))
    (data : ChildData.StoreData) (src : Write.Source w i sp ret (view b))
    (fd : (view b).regs[6] = (view a).regs[6])
    (channels : FsRun.SameChannels a.cpu.external b.cpu.external)
    (path : Span e sig P u a n b) (step : ChildData.VisitRows w e sig n b i sp ret v c d o) :
    Checked w e sig i u a v c d o := by
  refine ⟨step.2.prior path,?_⟩
  intro j z orig s issue start now next p changed
  obtain ⟨pipe,store⟩ := step.1 s now next p changed
  obtain ⟨lt,sel,pre,post,h⟩ :=
    cur.segment (s := s) (j := j) (u := u) data src fd channels (issue.symm ▸ orig) start pipe store changed
  exact ⟨lt,sel,pre,post,view b,h⟩

end Kernel.Proofs.Direct.ChildVector
