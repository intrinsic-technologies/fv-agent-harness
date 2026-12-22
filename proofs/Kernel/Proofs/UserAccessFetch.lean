import Kernel.Proofs.UserAccessRange
import Kernel.Proofs.UserAccessGuard

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option pp.maxSteps 500

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {n : Nat} {ip : Addr}
  {b : Nat → BitVec 8} {p : Nat → Address_Translation}

set_option hygiene false in
local macro "begin_fetch " nb:num : tactic => `(tactic| (
  have hg (state : BusCpu) : (get : Walk.Action BusCpu).run state = (.ok state,state) := rfl
  have hnull : (liftM (Null_Segment (afterFetches z n).CS) : Walk.Action Segment).run
      (afterFetches z n) = (.ok (nullDataSegment z.CS),afterFetches z n) := rfl
  have flat : FlatCode64 z.CS := by obtain ⟨_,_,_,_,rfl⟩ := v; exact h.flat
  have mode := (variantAttempt h v n).machine.lma
  unfold Mem_Fetch
  rw [accelerated_eq_self]
  unfold Mem_Fetch.source
  rw [← v.rip] at limit
  simp only [Int.cast_ofNat_Int, assert_of_true, Int.reduceLE, decide_true, ↓reduceIte, pure_bind,
    Int.reduceBEq, Bool.or_true, Bool.true_or, Nat.reduceDiv] at limit ⊢
  rw [specM_bind_run _ _ (hg _)]
  refine (specM_bind_run _ _ (value := $nb) rfl).trans ?_
  refine (specM_bind_run _ _
    (value := BitVec.add (BitVec.sub ip z.RIP) (BitVec.ofNat 64 $nb)) rfl).trans ?_
  have hguard : ¬X86.Runtime.Unsigned (BitVec.add (BitVec.sub ip z.RIP) (BitVec.ofNat 64 $nb)) > 15 := by
    change ¬(↑(BitVec.add (BitVec.sub ip z.RIP) (BitVec.ofNat 64 $nb)).toNat : Int) > 15
    omega
  simp only [hguard, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run _ _ (in64BitMode_of_flatCode64 (s := afterFetches z n) flat mode)).trans ?_
  simp only [↓reduceIte]
  rw [specM_bind_run _ _ (hg _),specM_bind_run _ _ hnull]
  refine (specM_bind_run _ _ (value := $nb) rfl).trans ?_
  rw [intRange_zero $nb _ (by decide)]))

set_option hygiene false in
local macro "good_byte " bits:num : tactic => `(tactic| (
  intro j _ hj
  have cur := ok j (by omega) z v
  cases cur with
  | fetched hc hl hp hb =>
    simp only [Int.zero_add]
    refine (specM_bind_run _ _ (add_int_nat ip j _)).trans ?_
    refine (specM_bind_run _ _ hc).trans ?_
    rw [specM_bind_run _ _ (hg _)]
    refine (specM_bind_run _ _ (s := afterFetches z (n+j+1))
      (by change (Translate_Logical_To_Linear _ _ z.CS true).run _ = _; exact hl)).trans ?_
    refine (specM_bind_run _ _ hp).trans ?_
    simp only [show (j : Int) * 8 ≤ $bits - 8 by omega, decide_true, ↓reduceIte, pure_bind]
    refine (specM_bind_run _ _ hb).trans ?_
    rw [writeSlice_immPartial (N := $bits) _ j]
    by_cases eq : j = 0
    · subst j
      rfl
    · simp [eq]
      rfl))

set_option hygiene false in
local macro "fetch_ok " nb:num bits:num : tactic => `(tactic| (
  begin_fetch $nb
  refine (specM_bind_run _ _ (specM_forIn_range'_run (fun j : Nat => (0 : Int) + j) _
    (fun j => ((⟨immPartial b j, maskPartial _ j⟩ : X86.Runtime.InitializedBits $bits),
      if j = 0 then X86.Runtime.InitializedBits.empty 64
        else X86.Runtime.InitializedBits.ofValue (p 0).translation1.physical_address,
      if j = 0 then none else some (p 0).translation1.memory_type))
    (fun j => afterFetches z (n+j)) $nb 0 ?_)).trans ?_
  · good_byte $bits
  · have hmask : maskPartial $bits $nb = 0 := by decide
    simp [x86_runtime, X86.Runtime.readInitialized, X86.__Trace_Physical_Mem,
      liftNoSourceException_eq, hmask, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, pure, ExceptT.pure, StateT.pure, Bind.bind]
    rfl))

theorem fetchOK (h : UserState.Hardware inst i s) (v : UserInstr.Prefix.Variant i s z)
    (size : Nat) (width : size = 8 ∨ size = 16 ∨ size = 32 ∨ size = 64)
    (limit : (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (size/8))).toNat ≤ 15)
    (ok : PrefixOK i s n ip b p (size/8)) :
    (Mem_Fetch ip size).run (afterFetches z n) =
      (.ok (immPartial b (size/8)),afterFetches z (n+size/8)) := by
  rcases width with rfl | rfl | rfl | rfl
  · fetch_ok 1 8
  · fetch_ok 2 16
  · fetch_ok 4 32
  · fetch_ok 8 64

set_option hygiene false in
local macro "fetch_error " nb:num bits:num : tactic => `(tactic| (
  begin_fetch $nb
  refine specM_bind_run_error _ _ (rangeError (fun j : Nat => (0 : Int) + j) _
    (fun j => ((⟨immPartial b j, maskPartial _ j⟩ : X86.Runtime.InitializedBits $bits),
      if j = 0 then X86.Runtime.InitializedBits.empty 64
        else X86.Runtime.InitializedBits.ofValue (p 0).translation1.physical_address,
      if j = 0 then none else some (p 0).translation1.memory_type))
    (fun j => afterFetches z (n+j)) $nb 0 k e (Nat.zero_le _) (by omega) ?_ ?_)
  · good_byte $bits
  · simp only [Int.zero_add]
    refine (specM_bind_run _ _ (add_int_nat ip k _)).trans ?_
    cases fail z v with
    | gpFault hc hl =>
      refine (specM_bind_run _ _ hc).trans ?_
      rw [specM_bind_run _ _ (hg _)]
      exact specM_bind_run_error _ _ hl
    | pageFault hc hl hp =>
      refine (specM_bind_run _ _ hc).trans ?_
      rw [specM_bind_run _ _ (hg _)]
      refine (specM_bind_run _ _ hl).trans ?_
      exact specM_bind_run_error _ _ hp))

theorem fetchError (h : UserState.Hardware inst i s) (v : UserInstr.Prefix.Variant i s z)
    (size : Nat) (width : size = 8 ∨ size = 16 ∨ size = 32 ∨ size = 64)
    (limit : (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (size/8))).toNat ≤ 15)
    {k : Nat} {e : Fault} (lt : k < size/8)
    (ok : PrefixOK i s n ip b p k) (fail : ByteAt i s n ip k (.error e)) :
    (Mem_Fetch ip size).run (afterFetches z n) = (.error e,afterFetches z (n+k+1)) := by
  rcases width with rfl | rfl | rfl | rfl
  · fetch_error 1 8
  · fetch_error 2 16
  · fetch_error 4 32
  · fetch_error 8 64

end Kernel.Proofs.Direct.UserAccess

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu}

theorem fetch (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (n : Nat) (ip : Addr) (size : Nat) (width : size = 8 ∨ size = 16 ∨ size = 32 ∨ size = 64) :
    ∃ (r : UserInstr.Result (BitVec size)) (count : Nat),
      (∀ err, r = .error err → UserInstr.Prefix.Fault err) ∧
      (∀ x, r = .ok x → count = size/8) ∧ count ≤ size/8 ∧
      (count = 0 ↔ 15 < (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (size/8))).toNat) ∧
      ∀ z, UserInstr.Prefix.Variant i s z →
        (Mem_Fetch ip size).run (afterFetches z n) = (r,afterFetches z (n+count)) := by
  by_cases over : 15 < (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (size/8))).toNat
  · refine ⟨.error gp,0,?_,by intro x hx; contradiction,Nat.zero_le _,iff_of_true rfl over,?_⟩
    · intro e he
      cases he
      exact ⟨⟨GP_Exception,0,0⟩,rfl,.inl rfl⟩
    · intro z v
      rw [← v.rip] at over
      exact fetchGuard (afterFetches z n) ip size width over
  obtain ⟨b,p,ok | ⟨k,e,lt,ok,fail⟩⟩ := fetchPrefix h cs holes backed n ip (size/8)
  · exact ⟨.ok (immPartial b (size/8)),size/8,by intro e he; contradiction,fun _ _ => rfl,
      Nat.le_refl _,iff_of_false (by omega) over,fun _ v => fetchOK h v size width (by omega) ok⟩
  · refine ⟨.error e,k+1,?_,by intro x hx; contradiction,lt,iff_of_false (by omega) over,
      fun _ v => fetchError h v size width (by omega) lt ok fail⟩
    intro err he
    cases he
    exact (fail s (.self i s)).fault

theorem fetch8 (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i) :
    UserInstr.Prefix.Bytes i s := by
  intro n ip fit
  obtain ⟨r,count,err,_,le,zero,run⟩ := fetch h cs holes backed n ip 8 (by decide)
  have one : count = 1 := by
    change count ≤ 1 at le
    change count = 0 ↔ 15 < (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat at zero
    omega
  subst count
  exact ⟨r,err,run⟩

end Kernel.Proofs.Direct.UserAccess
