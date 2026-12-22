import Kernel.Proofs.FlowCertAssemblyStrongFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootPair (VisitAt)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem StrongCallHeads.strong (h : StrongCallHeads) (first : StrongFirst) (cuts : StrongFamilyCuts)
    (answer : StrongRowTail AnswerStop)
    (finish : ∀ {w e sig b k x}, StrongCosted w e sig b (ScanStop w e sig b) k x →
      StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) k x) :
    StrongCases familyPoll := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w e sig b k x i p src
    exact (src.decodeStack p).mpr (cuts.decode p src)
  · intro w e sig b k i n ip entry src edge call other
    have answered : StrongCosted w e sig b (AnswerStop w e sig b k i)
        (k+1) (traceWith e sig b (k+1)) →
        StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b))
          (k+1) (traceWith e sig b (k+1)) := by
      rintro ⟨_,pos,plan⟩
      exact strongAfter plan pos (fun out => answer (k := k) (i := i) out)
    have blocking : StrongCosted w e sig b (MayPark w e sig b k i)
        (k+1) (traceWith e sig b (k+1)) →
        StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b))
          (k+1) (traceWith e sig b (k+1)) := by
      rintro ⟨_,pos,plan⟩
      apply strongAfter plan pos
      rintro l y (ready | parked)
      · exact answer (k := k) (i := i) ready
      exact finish (cuts.park (k := k) (i := i) parked)
    rcases syscallRanges (regRax (traceWith e sig b k).cpu).toNat with
      r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
    · rcases Nat.eq_zero_or_pos (regRax (traceWith e sig b k).cpu).toNat with zero | pos
      · exact blocking (h.read entry src edge call other zero)
      exact blocking (h.write entry src edge call other (by omega))
    · rcases r with rd | wr | poll
      · exact blocking (h.readv entry src edge call other rd)
      · exact blocking (h.writev entry src edge call other wr)
      exact blocking (h.poll entry src edge call other poll)
    · exact answered (h.files entry src edge call other r)
    · exact answered (h.closeSeek entry src edge call other r)
    · exact answered (h.paths entry src edge call other r)
    · exact answered (h.directories entry src edge call other r)
    · exact answered (h.memory entry src edge call other r)
    · exact answered (h.arch entry src edge call other r)
    · exact answered (h.fork entry src edge call other r)
    · by_cases closed : ExecClosed i (traceWith e sig b) k
      · exact answered (first.execDenied entry src edge call other ⟨r,closed⟩)
      obtain ⟨_,pos,plan⟩ := h.exec entry src edge call other ⟨r,closed⟩
      apply strongAfter plan pos
      rintro l y (ready | fresh | exited)
      · exact answer (k := k) (i := i) ready
      · exact finish (cuts.fresh fresh)
      exact finish (cuts.exited (k := k) (i := i) exited)
    · have which : (regRax (traceWith e sig b k).cpu).toNat = 24 ∨
          (regRax (traceWith e sig b k).cpu).toNat = 25 ∨
          (regRax (traceWith e sig b k).cpu).toNat = 26 := by omega
      rcases which with wait | leave | kill
      · exact blocking (h.wait4 entry src edge call other wait)
      · obtain ⟨_,pos,plan⟩ := first.exit entry src edge call other leave
        exact strongAfter plan pos (fun out => finish (cuts.exit out))
      exact answered (h.kill entry src edge call other kill)
    · exact answered (h.descriptors entry src edge call other r)
    · exact answered (first.getpid entry src edge call other r)
    · exact answered (h.timeRandom entry src edge call other r)
    · by_cases service : Transport.service KernelLinkMap.pinned (traceWith e sig b) k
      · rcases r with net | token
        · exact answered (h.network entry src edge call other ⟨net,service⟩)
        exact answered (h.token entry src edge call other ⟨token,service⟩)
      exact answered (first.refused entry src edge call other (.inr ⟨r,service⟩))
    · exact answered (first.refused entry src edge call other (.inl r))
  · intro w e sig b k x i y o p src eq tr log trap
    exact finish (cuts.fault p src eq tr log trap)
  rintro w e sig b k boot cov mode pc ((empty | rejected) | waiting)
  · exact cuts.empty boot cov mode pc empty
  · exact cuts.rejected boot cov mode pc rejected
  exact finish (cuts.idle boot cov mode pc waiting)

end Kernel.Proofs.Direct.Assembly.Slice
