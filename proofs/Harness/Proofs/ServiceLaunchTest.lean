import Harness.Proofs.ServiceLaunchToken
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

def keyPc (n i : Nat) (ok : Bool) : Nat :=
  if i = n then (if ok then 0x1a1d else 0x1a08) else 0x19b6

variable [DataModel σ] [StackModel σ] {n i : Nat} {ok : Bool}

structure KeyStep (origin s t : X86.State σ) (n i : Nat) (ok : Bool) : Prop where
  route : StartupCursor origin t (keyPc n i ok)
  keep : Keep s t [7,8,9,10]
  index : i < n → gpr t 8 = BitVec.ofNat 64 i
  flag : i < n → octet t 7 = marker (!ok)

omit [Bindings] [DataModel σ] [StackModel σ] in
theorem keyCompare (n i : Nat) (le : i ≤ n) (bound : n ≤ 1024) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 i) = decide (i = n) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,decide_eq_true_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),eq_comm]

theorem acceptByte (h : StartupCursor origin s 0x19ea)
    (idx : gpr s 8 = BitVec.ofNat 64 i) (lt : i < n) (bound : n ≤ 1024)
    (len : gpr s 0 = BitVec.ofNat 64 n) (flag : octet s 7 = marker (!ok)) :
    ∃ t, KeyStep origin s t n (i+1) ok := by
  obtain ⟨a,ha,ga⟩ := at19ea h
  obtain ⟨b,hb,gb,f⟩ := at19ed ha
  obtain ⟨c,hc,gc⟩ := at19f0 hb
  have next : gpr a 8 = BitVec.ofNat 64 (i+1) := by
    rw [ga,idx]; exact (BitVec.ofNat_add _ _).symm
  have size : gpr a 0 = BitVec.ofNat 64 n := by rw [ga]; exact len
  have keep : Keep s c [8] := by
    intro j hj
    rw [gc,gb,ga,setReg,ite_eq_right (by simpa using hj)]
  have keep' : Keep s c [7,8,9,10] := by
    intro j hj
    exact keep j (by simp at hj ⊢; exact hj.2.1)
  have saved : octet c 7 = marker (!ok) := by rw [octet,keep 7 (by decide)]; exact flag
  rw [f,next,size,keyCompare _ _ lt bound] at hc
  by_cases last : i+1 = n
  · rw [decide_eq_true last] at hc
    obtain ⟨d,hd,gd⟩ := at19f2 hc
    obtain ⟨e,he,ge,fe⟩ := at1a02 hd
    obtain ⟨t,ht,gt⟩ := at1a06 he
    have bit : cond e 4 = ok := by
      have value : octet d 7 = marker (!ok) := by rw [octet,gd]; exact saved
      rw [fe,value]; cases ok <;> rfl
    rw [bit] at ht
    refine ⟨t,by rw [keyPc,ite_eq_left last]; exact ht,?_,fun bad => False.elim (by omega),
      fun bad => False.elim (by omega)⟩
    intro j hj; rw [gt,ge,gd]; exact keep' j hj
  · rw [decide_eq_false last] at hc
    exact ⟨c,by rw [keyPc,ite_eq_right last]; exact hc,keep',
      fun _ => by rw [gc,gb]; exact next,fun _ => saved⟩

theorem rejectByte (h : StartupCursor origin s 0x19f4)
    (idx : gpr s 8 = BitVec.ofNat 64 i) (lt : i < n) (bound : n ≤ 1024)
    (lastIdx : gpr s 1 = BitVec.ofNat 64 (n-1)) :
    ∃ t, KeyStep origin s t n (i+1) false := by
  obtain ⟨a,ha,ga⟩ := at19f4 h
  obtain ⟨b,hb,gb⟩ := at19f8 ha
  obtain ⟨c,hc,gc,f⟩ := at19fb hb
  obtain ⟨d,hd,gd⟩ := at19fe hc
  have ix : gpr b 8 = BitVec.ofNat 64 i := by rw [gb,ga]; exact idx
  have size : gpr b 1 = BitVec.ofNat 64 (n-1) := by rw [gb,ga]; exact lastIdx
  rw [f,ix,size,keyCompare _ _ (by omega) (by omega)] at hd
  have keep : Keep s d [7,8,9,10] := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gd,gc,gb,ga]
    simp only [setReg,hj.1,hj.2.2.1,ite_false]
  by_cases last : i+1 = n
  · rw [decide_eq_true (show i = n-1 by omega)] at hd
    obtain ⟨t,ht,gt⟩ := at1a00 hd
    exact ⟨t,by rw [keyPc,ite_eq_left last]; exact ht,
      fun j hj => by rw [gt]; exact keep j hj,fun bad => False.elim (by omega),
      fun bad => False.elim (by omega)⟩
  · rw [decide_eq_false (show i ≠ n-1 by omega)] at hd
    obtain ⟨t,ht,gt⟩ := at19b3 hd
    refine ⟨t,by rw [keyPc,ite_eq_right last]; exact ht,?_,?_,?_⟩
    · intro j hj
      rw [gt,setReg,ite_eq_right (by simp at hj; exact hj.2.1)]
      exact keep j hj
    · intro _
      rw [gt,gd,gc,gb,ga]
      change gpr s 8 + 1 = _
      rw [idx]; exact (BitVec.ofNat_add _ _).symm
    · intro _
      simp +decide only [octet,gt,gd,gc,gb,setReg,↓reduceIte,narrow]

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
