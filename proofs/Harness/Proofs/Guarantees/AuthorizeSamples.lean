import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine JobChannel.HTTPS.Agent
open JobChannel (Bytes)
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n i : Nat} {w : TlsWrite} {x : TlsExchange}

structure SampledWrite (r : KernelRun) (k stop : Nat) (w : TlsWrite) : Prop where
  entered : ∃ i, k ≤ i ∧ w.tick = i+1 ∧
    serviceArrival r i SecureForeign.mbedtls_ssl_write.pc = true
  bound : w.tick ≤ stop
  bytes : w.bytes = serviceBytes r w.tick (gpr (slotCpu r w.tick) 6)
    (gpr (slotCpu r w.tick) 2).toNat

private def Samples (r : KernelRun) (k stop : Nat) (xs : List TlsExchange) : Prop :=
  ∀ x ∈ xs, ∀ w ∈ x.writes, SampledWrite r k stop w

private theorem samples_step {xs : List TlsExchange} (lo : k ≤ i)
    (prev : Samples r k i xs) : Samples r k (i+1) (observeTls r i xs) := by
  have old : Samples r k (i+1) xs := by
    intro x hx w hw
    obtain ⟨arr,le,bs⟩ := prev x hx w hw
    exact ⟨arr,Nat.le.step le,bs⟩
  let current := xs.headD { tick := i+1, body := [] }
  have head : ∀ w ∈ current.writes, SampledWrite r k (i+1) w := by
    cases xs with
    | nil => simp [current]
    | cons x tail => exact old x List.mem_cons_self
  have drop : Samples r k (i+1) (xs.drop 1) := by
    cases xs with
    | nil => simp [Samples]
    | cons x tail =>
      intro y mem
      exact old y (List.mem_cons_of_mem _ (show y ∈ tail from mem))
  simp only [observeTls]
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact old x hx
  split
  · rename_i entry
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨⟨i,lo,rfl,entry⟩,Nat.le_refl _,rfl⟩
      · exact head w hw
    · exact drop x hx
  split
  · split
    · rename_i w ws he
      have src : ∀ a ∈ w :: ws, SampledWrite r k (i+1) a := by
        rw [← he]
        exact head
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · obtain ⟨arr,le,bs⟩ := src w List.mem_cons_self
          exact ⟨arr,le,bs⟩
        · exact src a (List.mem_cons_of_mem _ ha)
      · exact drop x hx
    · exact old
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head
    · exact drop x hx
  · exact old

theorem sampledWrite (post : x ∈ tlsAttempts r k n) (written : w ∈ x.writes) :
    SampledWrite r k (k+n) w := by
  have history : Samples r k (k+n)
      ((List.range n).foldl (fun xs j => observeTls r (k+j) xs) []) := by
    clear post written
    induction n with
    | zero => simp [Samples]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact samples_step (Nat.le_add_right _ _) ih
  exact history x (List.mem_reverse.mp post) w written

theorem SampledWrite.buffer {chunk : Bytes} (sample : SampledWrite r k i w)
    (args : WriteArgs (slotCpu r w.tick) chunk) : w.bytes = chunk := by
  rw [sample.bytes,args.size]
  exact serviceBytes_of_resident args.bytes.data

end Harness.Proofs.ServiceObservable
