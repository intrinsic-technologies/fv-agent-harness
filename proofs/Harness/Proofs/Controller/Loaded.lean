import Harness.Proofs.Controller.Placement
import Harness.Proofs.Controller.Crt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

variable {ed : Edition} {cfg : Harness.Config} {z : Cpu a pages}

theorem Contains.dataAt (h : Contains img ed z.external)
    (lo : seenAddr.toNat ≤ x.toNat) (hi : x.toNat+n ≤ seenAddr.toNat+0x3450a0) :
    DataReadable z x n ∧ DataWritable z x n := by
  exact Slot3.perms (Slot3.usable blankSpan h.zero lo (by rw [blankLen]; exact hi))
    (Nat.le_trans hi (by decide))

theorem Contains.span (h : Contains img ed z.external)
    (lo : seenAddr.toNat ≤ x.toNat) (hi : x.toNat+n ≤ seenAddr.toNat+0x3450a0) :
    Controller.Span z x n := by
  have lim : seenAddr.toNat+0x3450a0 ≤ 2^64 := by decide
  refine ⟨by omega,?_⟩
  intro j lt
  have eq := bumpNat (x := x) (i := j) (by omega)
  apply (h.dataAt (x := bump x j) (n := 1) _ _).2
  · rw [eq]; exact Nat.le_trans lo (Nat.le_add_right ..)
  · rw [eq,Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left lt _) hi

theorem Contains.space (h : Contains img ed z.external) : Space z :=
  ⟨(h.dataAt (by decide) (by decide)).2,(h.dataAt (by decide) (by decide)).1,
   (h.dataAt (by decide) (by decide)).2,h.span (by decide) (by decide),
   h.span (by decide) (by decide)⟩

theorem Contains.arena (h : Contains img ed z.external) : Arena z := by
  intro v n ok
  rcases ok with g|k
  · exact h.dataAt (Nat.le_trans (by decide) g.1) (Nat.le_trans g.2 (by decide))
  · have hi : v.toNat+n ≤ Slot3.stackPage.toNat+pageData.length := by rw [pageLen]; exact k.2
    exact Slot3.perms (Slot3.usable pageSpan h.stack k.1 hi) (Nat.le_trans k.2 (by decide))

theorem Contains.source (h : Contains img ed z.external)
    (chunk : Chunk img i b) (fits : i + b.length ≤ ed.roSize) :
    ByteSource z (bump initialAddr i) b := by
  have len := roLen img ed
  have space := roSpan img ed
  have lim := (fragmentsFit ed).2.2
  constructor
  · intro j lt
    rw [← bump_add]
    have pos := advanced space (show i+j ≤ (Slot2.constants img ed).length by omega)
    refine (Slot3.perms (Slot3.usable space h.constants ?_ ?_) ?_).1
    · rw [pos]; omega
    · rw [pos]; omega
    · rw [pos]
      exact Nat.le_trans (by omega : initialAddr.toNat + (i+j) + 1 ≤ initialAddr.toNat+4096)
        (by decide)
  · intro j lt
    rw [← bump_add]
    have byte := h.constants (i+j) (by omega)
    simp only [Slot2.constants,List.getElem_ofFn] at byte
    exact byte.trans (congrArg some (chunk ⟨j,lt⟩))

theorem Contains.prompt (h : Contains img ed z.external) (f : File img ed cfg) :
    Prompt z ed cfg := by
  have fit := fragmentsFit ed
  have first := h.source f.first (by rw [Nat.zero_add,f.firstLen]; exact fit.1)
  have last := h.source f.last (by rw [f.lastLen]; exact fit.2.1)
  rw [bump_zero] at first
  rw [ed.location] at last
  exact ⟨first,last,f.firstLen,f.lastLen⟩

theorem ready (a : Home) (seed : Ram) (f : File img ed cfg) :
    Controller.Ready img (start a img ed seed) ed cfg := by
  have all := installed a seed f
  exact ⟨f.code,⟨f.image,by rw [f.size]; decide,all.mapped f,Virtual.wide _ _,initial_ready ..,rfl⟩,
    by kernel_rfl,all.arena,all.prompt f,all.space⟩

end JobChannel.Controller.Slot2
