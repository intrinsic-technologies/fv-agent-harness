import Kernel.Proofs.UserInstrSib

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s : BusCpu} {n : Nat} {c : Instruction_Context} {ip : Addr}

namespace Prefix

abbrev AddressResult := Addr × Segment × Addr × Bool × Bool

def AddressOK (s : BusCpu) (c : Instruction_Context) (ip : Addr) (value : AddressResult) : Prop :=
  Resolved s c value.2.1 ∧ Advanced ip value.2.2.1

private theorem defaultSeg (p : Prop) [Decidable p] :
    OperandRead i s n (if p then (do pure (← get).SS) else (do pure (← get).DS))
      (fun a => a = s.DS ∨ a = s.SS) := by
  split
  · refine .done _ s.SS (.inr rfl) ?_
    rintro _ ⟨_,_,_,_,rfl⟩
    rfl
  · refine .done _ s.DS (.inl rfl) ?_
    rintro _ ⟨_,_,_,_,rfl⟩
    rfl

private theorem base [inst : Bindings] (d : DecoderState inst i s)
    (legacy : Legacy s c) (disp next : Addr) (adv : Advanced ip next)
    (p : Prop) [Decidable p] (r : BitVec 5) (rsp : Bool) :
    OperandRead i s n (do
      let seg ← (do if p then pure (← get).SS else pure (← get).DS)
      let b ← Read_GPR r c.address_size
      let x ← Std.Bits.Sign_Extend (source_size := c.address_size) b 64
      let eff ← Get_Effective_Segment c (← Runtime.readInitialized (some seg))
      pure ((← Runtime.InitializedBits.read (Runtime.InitializedBits.ofValue (size := 64) (BitVec.add x disp))),
        eff,next,false,rsp)) (AddressOK s c ip) := by
  have width := legacy.address
  refine OperandRead.bind _ _ (defaultSeg p) ?_
  intro seg j ok
  refine OperandRead.read _ _ (.reg d.mode _ _ (by omega) (by omega)) ?_
  intro b k
  refine OperandRead.extend _ _ _ (.inr width) ?_
  intro x
  refine OperandRead.step _ _ seg (fun _ => rfl) ?_
  rw [getEffectiveSegment_run_eff _ _ legacy.1.1.1]
  refine .done _ (x + disp,effSegment c seg,next,false,rsp) ⟨?_,adv⟩ (fun _ _ => rfl)
  rcases ok with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem displacement [inst : Bindings] (d : DecoderState inst i s)
    (ip : Addr) (mod : BitVec 2) (scale : Int) (k : Addr × Addr → SM AddressResult)
    (rest : ∀ disp next j, Advanced ip next → OperandRead i s j (k (disp,next)) (AddressOK s c ip)) :
    OperandRead i s n (do
      let pair ← do
        if mod == 0 then pure ((← Std.Bits.Zero 64),ip)
        else if mod == 1 then
          pure ((← Std.Bits.Multiply_int (n := 64)
            (← Std.Bits.Sign_Extend (source_size := 8) (← Mem_Fetch ip 8) 64) scale),
            (← Std.Bits.Add_int (n := 64) ip 1))
        else
          pure ((← Std.Bits.Sign_Extend (source_size := 32) (← Mem_Fetch ip 32) 64),
            (← Std.Bits.Add_int (n := 64) ip 4))
      k pair) (AddressOK s c ip) := by
  refine OperandRead.branch _ _ _ ?_ (OperandRead.branch _ _ _ ?_ ?_)
  · refine OperandRead.step _ _ 0 (fun _ => rfl) ?_
    rw [pure_bind]
    exact rest _ _ _ ⟨0,by decide,(BitVec.add_zero ip).symm⟩
  · refine OperandRead.read _ _ (d.bytes.fetch _) ?_
    intro b j
    refine OperandRead.extend _ _ _ (by decide) ?_
    intro x
    refine OperandRead.multiply _ _ _ ?_
    refine OperandRead.add ip 1 _ ?_
    rw [pure_bind]
    exact rest _ _ _ ⟨1,by decide,rfl⟩
  · refine OperandRead.read _ _ (d.fetch _ 32 (by decide)) ?_
    intro b j
    refine OperandRead.extend _ _ _ (by decide) ?_
    intro x
    refine OperandRead.add ip 4 _ ?_
    rw [pure_bind]
    exact rest _ _ _ ⟨4,by decide,rfl⟩

theorem effective [inst : Bindings] (d : DecoderState inst i s) (legacy : Legacy s c)
    (n : Nat) (ip : Addr) (mod : BitVec 2) (rm : BitVec 3) (scale : Int) (hm : mod ≠ 3) :
    OperandRead i s n (Effective_Address c.address_size c mod rm scale ip) (AddressOK s c ip) := by
  have mode := legacy.1.1.1
  have size : (c.address_size == 16 || c.address_size == 32 || c.address_size == 64) = true := by
    rcases legacy.address with h | h <;> rw [h] <;> rfl
  have big : (c.address_size == 16) = false := by
    rcases legacy.address with h | h <;> rw [h] <;> rfl
  have valid : (mod != 3) = true := by simpa using hm
  unfold Effective_Address
  rw [assert_of_true size,pure_bind,assert_of_true valid,pure_bind]
  simp only [big,Bool.false_eq_true,↓reduceIte]
  refine OperandRead.branch _ _ _ ?_ (OperandRead.branch _ _ _ ?_ ?_)
  · refine OperandRead.bind _ _ (sib d legacy n ip mod scale hm) ?_
    rintro ⟨seg,b,ix,sc,next,rsp⟩ j ⟨good,adv⟩
    refine OperandRead.multiply _ _ _ ?_
    rw [getEffectiveSegment_run_eff _ _ mode]
    refine OperandRead.step _ _ (effSegment c seg) (fun _ => rfl) ?_
    refine .ret _ ⟨?_,adv⟩
    change Resolved s c (effSegment c seg)
    change Resolved s c seg at good
    rcases good with rfl | rfl
    · exact .inl (effSegment_idem _ _)
    · exact .inr (effSegment_idem _ _)
  · refine OperandRead.read _ _ (d.fetch _ 32 (by decide)) ?_
    intro b j
    refine OperandRead.extend _ _ _ (by decide) ?_
    intro x
    refine OperandRead.add ip 4 _ ?_
    refine .done _ (x,effSegment c s.DS,BitVec.add ip 4#64,c.is_mode64,false)
      ⟨.inl rfl,4,by decide,rfl⟩ ?_
    intro z v
    refine (specM_bind_run _ _ (get_run (afterFetches z j))).trans ?_
    rw [getEffectiveSegment_run_eff _ _ mode]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine displacement d ip mod scale _ ?_
    intro disp next j adv
    exact base d legacy disp next adv _ _ _

end Prefix

theorem DecoderState.address [inst : Bindings] (d : DecoderState inst i s)
    (legacy : Prefix.Legacy s c) (n : Nat) (ip : Addr) (mod : BitVec 2) (rm : BitVec 3)
    (scale : Int) (hm : mod ≠ 3) :
    ∃ (r : Result Prefix.AddressResult) (j : Nat), (∀ err, r = .error err → Prefix.Fault err) ∧
      (∀ off seg next rip rsp, r = .ok (off,seg,next,rip,rsp) →
        (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) ∧
        ∃ k : Nat, k ≤ 5 ∧ next = ip + BitVec.ofNat 64 k) ∧
      ∀ z, Prefix.Variant i s z →
        (Effective_Address c.address_size c mod rm scale ip).run (afterFetches z n) =
          (r,afterFetches z j) := by
  obtain ⟨r,j,f,ok,run⟩ := Prefix.effective d legacy n ip mod rm scale hm
  exact ⟨r,j,f,fun _ _ _ _ _ eq => ok _ eq,run⟩

end Kernel.Proofs.Direct.UserInstr
