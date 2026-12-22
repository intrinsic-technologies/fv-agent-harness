import Harness.Proofs.ProcessKernel
import Harness.Spec.Headline.Wire

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWire
open Harness.Spec.Runtime Harness.Spec.Headline JobChannel.HTTPS.Agent
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees Kernel.Spec.Statement

structure Send where
  issue : Nat
  doorbell : Nat
  frame : ByteArray

structure Posted (r : KernelRun) (t : Nat) (a : Send) : Prop where
  before : a.doorbell < t
  request : Transport.request KernelLinkMap.pinned large r.state a.issue a.doorbell 34
  bell : Tx.txDoorbellWrites (r.obs a.doorbell) ≠ []
  first : ∀ u, a.issue ≤ u → u < a.doorbell → Tx.txDoorbellWrites (r.obs u) = []
  size : (regRsi (r.state a.issue).cpu).toNat = a.frame.size
  data : ∀ i : Fin a.frame.size, userMappedByte (r.state a.issue).cpu.external
    ((regRdi (r.state a.issue).cpu).toNat + i.val) a.frame[i.val]

def submissions (r : KernelRun) (n : Nat) :=
  prefixEvents (fun j => (Tx.txDoorbellWrites (r.obs j)).map fun e =>
    Transport.submitted (r.state j) e.value.toNat) n

def Ordered (r : KernelRun) (t : Nat) (xs : List Send) : Prop :=
  (∀ a ∈ xs, Posted r t a) ∧ xs.Pairwise (fun a b => a.doorbell < b.issue)

variable {r : KernelRun} {t : Nat}

theorem submitted (ok : FramesFromService r t) (n : Nat) (le : n ≤ t) :
    ∃ xs : List Send, xs.map Send.frame = submissions r n ∧ Ordered r n xs := by
  induction n with
  | zero => exact ⟨[],rfl,by simp [Ordered]⟩
  | succ n ih =>
    obtain ⟨xs,frames,posted,ordered⟩ := ih (Nat.le_of_succ_le le)
    have kept : ∀ a ∈ xs, Posted r (n+1) a :=
      fun a h => { posted a h with before := Nat.lt_succ_of_lt (posted a h).before }
    unfold submissions prefixEvents
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    change ∃ ys : List Send, ys.map Send.frame = submissions r n ++ _ ∧ _
    rw [← frames]
    cases hb : Tx.txDoorbellWrites (r.obs n) with
    | nil => exact ⟨xs,by simp,kept,ordered⟩
    | cons e es =>
      have pub := (ok.2 n le).2 e (by rw [hb]; exact List.mem_cons_self)
      obtain ⟨one,_,_,_,_,_,_,j,req,size,first,_,data⟩ := pub
      have tail : es = [] := (List.cons.inj (hb.symm.trans one)).2
      subst es
      let a : Send := ⟨j,n,Transport.submitted (r.state n) e.value.toNat⟩
      have now : Posted r (n+1) a :=
        ⟨Nat.lt_succ_self n,req,by change Tx.txDoorbellWrites (r.obs n) ≠ []; simp [hb],
          first,size,data⟩
      refine ⟨xs ++ [a],by simp [a],?_,List.pairwise_append.mpr ⟨ordered,by simp,?_⟩⟩
      · intro b mem
        rcases List.mem_append.mp mem with old | new
        · exact kept b old
        · exact (List.mem_singleton.mp new).symm ▸ now
      · intro b old c new
        obtain rfl := List.mem_singleton.mp new
        exact Nat.lt_of_not_ge fun h => (posted b old).bell
          (first b.doorbell h (posted b old).before)

theorem orderedWire (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered t) :
    ∃ xs : List Send, xs.map Send.frame = wire r t ∧ Ordered r t xs := by
  have ok := ProcessKernel.frames kernel cov
  obtain ⟨xs,eq,all,pairs⟩ := submitted ok t (Nat.le_refl _)
  have pre : (wire r t).IsPrefix (submissions r t) := ok.1
  obtain ⟨rest,tail⟩ := pre
  refine ⟨xs.take (wire r t).length,?_,fun a mem => all a (List.mem_of_mem_take mem),pairs.take⟩
  rw [List.map_take,eq,← tail,List.take_append_of_le_length (Nat.le_refl _),List.take_length]

end Harness.Proofs.ProcessWire
