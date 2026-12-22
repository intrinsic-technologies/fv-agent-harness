import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 1024
set_option maxHeartbeats 150000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Spec.Headline

open JobChannel.HTTPS.Agent
attribute [local irreducible] Harness.Spec.Runtime.Run.state

theorem TlsLibraryContractAt.mono {r : KernelRun} {t m : Nat}
    (h : TlsLibraryContractAt r t) (le : m ≤ t) : TlsLibraryContractAt r m := by
  intro k first km key
  obtain ⟨segment,timeout,close⟩ := h k first (Nat.le_trans km le) key
  refine ⟨?_,?_,?_⟩
  · intro i start ki lo hi f call entry outside args caller pending user code
    obtain ⟨stop,lower,upper,ticks,result⟩ :=
      segment i start ki lo (Nat.le_trans hi le) f call outside args caller pending user code
    by_cases cut : stop ≤ m
    · refine ⟨stop,lower,cut,ticks,?_⟩
      rcases result with ⟨eq,atEnd⟩ | ⟨d,eq,sd,_,bio⟩ | ⟨d,eq,sd,_,ret⟩
      · have same : m = t := by omega
        subst m
        exact .inl ⟨eq,atEnd⟩
      · exact .inr (.inl ⟨d,eq,sd,by omega,bio⟩)
      · exact .inr (.inr ⟨d,eq,sd,by omega,ret⟩)
    · have tick := ticks m hi (Nat.lt_of_not_ge cut)
      exact ⟨m,hi,Nat.le_refl _,fun j a b => ticks j a (by omega),
        .inl ⟨rfl,fun live => ⟨(tick.2 live).1,(tick.2 live).2.1⟩⟩⟩
  · intro i f a b ki ia ab bm call entry outside args caller pending send data user ret err inside
    obtain ⟨quiet,negative,retry⟩ := timeout i f a b ki ia ab (Nat.lt_of_lt_of_le bm le)
      call outside args caller pending send data user ret err inside
    exact ⟨fun u bu um => quiet u bu (Nat.lt_of_lt_of_le um le),
      fun u bu um => negative u bu (Nat.le_trans um le),
      fun n bn nm => retry n bn (Nat.lt_of_lt_of_le nm le)⟩
  · intro i a b n ki ia ab bn nm
    exact close i a b n ki ia ab bn (Nat.lt_of_lt_of_le nm le)

end Harness.Spec.Headline

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine Kernel.Spec.Guarantees JobChannel.HTTPS.Agent
open JobChannel (Bytes)
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i j n : Nat}

theorem serviceUser_iff :
    serviceUser r i = true ↔ (r.state i).cpu.CPL = 3 ∧ Transport.active (r.state i) 0 := by
  simp only [serviceUser, Transport.active, Bool.and_eq_true, beq_iff_eq]

theorem arrival_iff {off : Nat} : serviceArrival r i off = true ↔
    serviceUser r i = true ∧ serviceUser r (i+1) = true ∧
    (r.state (i+1)).cpu.RIP = pcAt off := by
  simp only [serviceArrival, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem kernel_quiet (kernel : (r.state i).cpu.CPL ≠ 3 ∨ (r.state (i+1)).cpu.CPL ≠ 3)
    (xs : List TlsExchange) : observeTls r i xs = xs := by
  have absent (off : Nat) : serviceArrival r i off = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨a,b,_⟩ := arrival_iff.mp h
    exact kernel.elim (· (serviceUser_iff.mp a).1) (· (serviceUser_iff.mp b).1)
  simp only [observeTls, absent, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem attempted_at {t : Nat} (lt : t < n)
    (entry : serviceArrival r (k+t) SecureForeign.mbedtls_ssl_write.pc = true) :
    let s := (r.state (k+t+1)).cpu
    ((tlsAccepted r k t).length, serviceBytes r (k+t+1) (gpr s 6) (gpr s 2).toNat) ∈
      tlsAttempted r k n := by
  refine List.mem_filterMap.mpr ⟨t,List.mem_range.mpr lt,?_⟩
  simp only [entry,↓reduceIte]

theorem serviceBytes_of_resident {p : Word} {bs : Bytes}
    (h : Resident (slotCpu r i).external p bs) :
    serviceBytes r i p bs.length = bs := by
  apply List.ext_getElem
  · simp only [serviceBytes,List.length_map,List.length_range]
  intro j _ hj
  simp only [serviceBytes,List.getElem_map,List.getElem_range,memByte]
  rw [h j hj]
  rfl

private theorem preserve_no_writes {xs : List TlsExchange}
    (old : ∀ x ∈ xs, x.writes = [])
    (silent : serviceArrival r i SecureForeign.mbedtls_ssl_write.pc = false) :
    ∀ x ∈ observeTls r i xs, x.writes = [] := by
  have head (d : TlsExchange) (h : d.writes = []) : (xs.headD d).writes = [] := by
    cases xs with
    | nil => exact h
    | cons x tail => exact old x (by simp)
  have none : (xs.headD { tick := i+1, body := [] }).writes = [] := head _ rfl
  have drop : ∀ x ∈ xs.drop 1, x.writes = [] := by
    cases xs with
    | nil => simp
    | cons x tail =>
      intro y mem
      exact old y (List.mem_cons_of_mem _ (show y ∈ tail from mem))
  simp only [observeTls, silent, Bool.false_eq_true, ↓reduceIte, none]
  split
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · exact old _ mem
  split
  · exact old
  split
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · exact drop _ mem
  · exact old

theorem no_writes
    (silent : ∀ i < n, serviceArrival r (k+i) SecureForeign.mbedtls_ssl_write.pc = false) :
    ∀ x ∈ tlsAttempts r k n, x.writes = [] := by
  simp only [tlsAttempts,List.mem_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact preserve_no_writes (ih fun i lt => silent i (by omega)) (silent n (by omega))

theorem no_plaintext
    (silent : ∀ i < n, serviceArrival r (k+i) SecureForeign.mbedtls_ssl_write.pc = false) :
    tlsOut r k n = [] ∧ tlsAttempted r k n = [] ∧ tlsAccepted r k n = [] := by
  have absent := no_writes silent
  refine ⟨?_,?_,?_⟩
  · unfold tlsOut
    have filtered : ((tlsAttempts r k n).filter fun x => !x.writes.isEmpty) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x mem
      simp [absent x mem]
    rw [filtered,List.map_nil]
  · clear absent
    unfold tlsAttempted
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.filterMap_append,ih (fun i lt => silent i (by omega))]
      simp [silent n (by omega)]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x mem
    simp [TlsExchange.sent,absent x mem]

private theorem guard_failure (now deadline finish : Word) :
    (now = 0 ∨ (0 < now.toNat ∧ (deadline.toNat ≤ now.toNat ∨ finish.toNat ≤ now.toNat))) ↔
      inTime now deadline finish = false := by
  by_cases zero : now = 0
  · simp [inTime,zero]
  have pos : 0 < now.toNat := Nat.pos_of_ne_zero (fun h => zero (BitVec.eq_of_toNat_eq h))
  by_cases early : now.toNat < deadline.toNat
  · by_cases live : now.toNat < finish.toNat
    · simp [inTime,early,live,Nat.not_le.mpr early,Nat.not_le.mpr live]
    · simp [inTime,pos,live,Nat.le_of_not_gt live]
  · simp [inTime,pos,early,Nat.le_of_not_gt early]

theorem readClockFailure_iff (s : SlotCPU) :
    (∃ reason : ReadClockFailure, reason.observed s) ↔
      inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) = false := by
  rw [← guard_failure]
  constructor
  · rintro ⟨reason,h⟩
    cases reason with
    | zeroClock => exact Or.inl h
    | expired => exact Or.inr h
  · rintro (h | h)
    · exact ⟨.zeroClock,h⟩
    · exact ⟨.expired,h⟩

end Harness.Proofs.ServiceObservable
