import Harness.Proofs.SpecSupport.Platform.Publication
import Harness.Proofs.SpecSupport.Integration.Budget

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees
variable {r : KernelRun} {j j' n n' p q id id' k : Nat} {f g : ByteArray}

def Posted (r : KernelRun) (j p id : Nat) (f : ByteArray) :=
  Tx.publication KernelLinkMap.pinned large r.world r.state r.obs j p id f

theorem Posted.one (a : Posted r j p id f) :
    Tx.publishedCount r.obs j = p ∧ Tx.publishedCount r.obs (j+1) = p+1 := by
  refine ⟨a.2.2.2.1.symm,?_⟩
  rw [pubSucc,a.2.2.2.2.1,← a.2.2.2.1]
  rfl

theorem Posted.buffer (a : Posted r j p id f) :
    ∀ z : Fin f.size, PhysicalMemory.read (r.state j).cpu.external
      (Tx.bufferAddr id + BitVec.ofNat 64 z.val) = some f[z.val] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,valid⟩ := a
  obtain ⟨_,c,v,x,y,cv,charge,_,_,_,_,_,_,_,_,stable⟩ := valid
  have start := charge.1
  have middle := charge.2.1
  have finish := charge.2.2.1
  exact (stable j (by omega) (Nat.le_refl _)).2.2

theorem Posted.unique (a : Posted r j p id f) (b : Posted r j' p id' g) :
    j = j' ∧ id = id' ∧ f = g := by
  have eq : j = j' := by
    have ⟨lo,hi⟩ := a.one
    have ⟨lo',hi'⟩ := b.one
    rcases Nat.lt_trichotomy j j' with lt | same | gt
    · have := pubLe r (show j+1 ≤ j' from lt); omega
    · exact same
    · have := pubLe r (show j'+1 ≤ j from gt); omega
  subst j'
  have ctrl := a.2.2.2.2.2.2.2.1
  have ctrl' := b.2.2.2.2.2.2.2.1
  have metaId := a.2.2.2.2.2.2.2.2.1
  have metaId' := b.2.2.2.2.2.2.2.2.1
  have same : id = id' := by omega
  subst id'
  refine ⟨rfl,rfl,?_⟩
  have len : f.size = g.size := by omega
  apply ByteArray.ext
  apply Array.ext len
  exact fun i hi hj => Option.some.inj ((a.buffer ⟨i,hi⟩).symm.trans (b.buffer ⟨i,hj⟩))

theorem Kernel.ordinal (kernel : Kernel) (covered : r.Covered n) (lt : p < Tx.emittedCount r.obs n) :
    ∃ t j id f, t < n ∧ Tx.emittedCount r.obs t = p ∧ Sent r t j id f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    by_cases prior : p < Tx.emittedCount r.obs n
    · obtain ⟨t,j,i,f,le,eq,sent⟩ := ih (covered.mono (Nat.le_succ _)) prior
      exact ⟨t,j,i,f,Nat.lt_succ_of_lt le,eq,sent⟩
    rw [sentSucc] at lt
    have present : (r.obs n).txFrames ≠ [] := by
      intro nil
      rw [nil,List.length_nil,Nat.add_zero] at lt
      contradiction
    obtain ⟨j,i,f,sent⟩ := (kernel.step r n covered).sent present
    rw [sent.packet,List.length_singleton] at lt
    exact ⟨n,j,i,f,Nat.lt_succ_self _,by omega,sent⟩

theorem Posted.delivered (posted : Posted r j p id f) (kernel : Kernel) (covered : r.Covered n) :
    (∃ t, t < n ∧ Sent r t j id f) ↔ p < Tx.emittedCount r.obs n := by
  constructor
  · rintro ⟨t,lt,sent⟩
    rw [← posted.one.1,← sent.ordinal]
    exact sent.before lt
  · intro lt
    obtain ⟨t,j',id',g,lt,ord,sent⟩ := kernel.ordinal covered lt
    have other : Posted r j' p id' g := ord ▸ sent.publish
    obtain ⟨rfl,rfl,rfl⟩ := posted.unique other
    exact ⟨t,lt,sent⟩

structure Accounted (r : KernelRun) (n : Nat) : Prop where
  count : Tx.emittedCount r.obs n ≤ Tx.publishedCount r.obs n
  covered : ∀ t < n, (r.obs t).txFrames ≠ [] →
    ∃ j id f, Sent r t j id f ∧ (∀ t' i g, Sent r t' j i g → t' = t)
  inOrder : ∀ j < n, ∀ p id f, Posted r j p id f →
    ((∃ t, t < n ∧ Sent r t j id f) ↔ p < Tx.emittedCount r.obs n)
  final : ∀ t < n, ∀ j id f, Sent r t j id f → (r.state t).cpu.CPL = 3 →
    ∀ k, t < k → k < n → (r.obs k).txFrames = []
  scope : r.Covered n
  budget : Tx.emittedCount r.obs n ≤ 1048576 ∧
    ((prefixEvents (fun i => (r.obs i).txFrames) n).map ByteArray.size).sum ≤ 1073741824

theorem Kernel.accounted (kernel : Kernel) (r : KernelRun) (n : Nat) (covered : r.Covered n) :
    Accounted r n := by
  have caps := Integration.Budget.budgetOfIsolation kernel.confinement.transport
    r.world r.env r.signals r.initial r.boot n covered
  obtain ⟨hf,hb⟩ := Integration.Budget.emittedTotals r.env r.signals r.initial n
  rw [hf,hb] at caps
  refine ⟨kernel.limit r n covered,?_,fun _ _ _ _ _ h => h.delivered kernel covered,
    ?_,covered,caps⟩
  · intro t lt out
    obtain ⟨j,i,f,sent,_,single⟩ := kernel.singleUse (covered.mono lt) out
    exact ⟨j,i,f,sent,single⟩
  · exact fun _ _ _ _ _ a user _ lt hi => a.finalDelivery kernel user lt (covered.mono hi)

end JobChannel.HTTPS.Agent
