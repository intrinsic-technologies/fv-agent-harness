import Harness.Proofs.ServiceHistoryFieldSites
import Harness.Spec.Service.HistoryField

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {hi lo : UInt8} {v w : BitVec 32}

def encoded (ch : UInt8) : BitVec 32 := ((hex ch).map word32).getD 0xffffffff

private def diff (ch : UInt8) (d : Word) :=
  ((((ch.toBitVec.setWidth 64 + d).setWidth 32).setWidth 64).setWidth 8).toNat

private def add (ch : UInt8) (d : BitVec 32) :=
  ((((ch.toBitVec.setWidth 64).setWidth 32 + d).setWidth 64).setWidth 32)

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]
private theorem digits : ∀ ch : UInt8,
    (if diff ch 0xffffffffffffffd0 ≤ 9 then add ch 0xffffffd0
      else if diff ch 0xffffffffffffff9f < 6 then add ch 0xffffffa9 else 0xffffffff)
       = encoded ch := by decide +kernel

private theorem fits : ∀ z : UInt8, ∀ n : Fin 16, hex z = some n.val →
    (encoded z).toNat = n.val := by
  intro z n e
  rw [encoded,e]
  exact natWord32 (by omega)

private theorem small {z : UInt8} {n : Nat} (h : hex z = some n) : n < 16 := by
  unfold hex at h
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  contradiction

theorem ctrl_iff : (control hi lo).isSome = true ↔
    (encoded hi).toNat ≤ 1 ∧ (encoded lo).msb = false ∧ (encoded lo ||| encoded hi) ≠ 0 := by
  unfold control
  cases a : hex hi with
  | none => simp [encoded,a]
  | some u =>
    have us := small a
    have hu : (encoded hi).toNat = u := fits hi ⟨u,us⟩ a
    cases b : hex lo with
    | none => simp [encoded,b]; intro; rfl
    | some v =>
      have vs := small b
      have hv : (encoded lo).toNat = v := fits lo ⟨v,vs⟩ b
      have nz : (encoded lo ||| encoded hi) ≠ 0 ↔ 0 < u+v := by
        change ¬ (encoded lo ||| encoded hi) = 0#32 ↔ _
        rw [BitVec.or_eq_zero_iff,← BitVec.toNat_inj (x := encoded lo),
          ← BitVec.toNat_inj (x := encoded hi),hv,hu]
        simp only [BitVec.toNat_zero]; omega
      rw [BitVec.msb_eq_decide,hu,hv,nz]
      by_cases ok : u ≤ 1 ∧ 0 < u+v
      · simp [ok,guard]; omega
      · simp [ok,guard]
        change false = true ↔ _
        constructor
        · intro bad; contradiction
        · intro bad; omega

end

variable [StackModel σ]

theorem high (h : Binary.Site code s 0x2b43) (ch : UInt8)
    (value : gpr s 2 = ch.toBitVec.setWidth 64) :
    ∃ t, Cursor code s t 0x2b64 ∧ Keep s t [2,6] ∧ dword t 2 = encoded ch := by
  obtain ⟨a,pa,ga⟩ := at2b43 h.start
  obtain ⟨b,pb,gb,fb⟩ := at2b46 pa
  obtain ⟨c,pc,gc⟩ := at2b4a pb
  have e : (octet a 6).toNat = diff ch 0xffffffffffffffd0 := by
    rw [octet,ga,value]; rfl
  rw [fb,e] at pc
  have dig := digits ch
  have start : gpr c 2 = ch.toBitVec.setWidth 64 := by rw [gc,gb,ga]; exact value
  by_cases num : diff ch 0xffffffffffffffd0 ≤ 9
  · rw [decide_eq_true num] at pc
    rw [ite_eq_left num] at dig
    obtain ⟨d,pd,gd⟩ := at2b4c pc
    obtain ⟨t,pt,gt⟩ := at2b4f pd
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · rw [dword,gt,gd,dword,start]; exact dig
  rw [decide_eq_false num] at pc
  rw [ite_eq_right num] at dig
  obtain ⟨d,pd,gd⟩ := at2b51 pc
  obtain ⟨e,pe,ge,fe⟩ := at2b54 pd
  obtain ⟨f,pf,gf⟩ := at2b58 pe
  have letter : (octet d 6).toNat = diff ch 0xffffffffffffff9f := by
    rw [octet,gd,start]; rfl
  rw [fe,letter] at pf
  by_cases alpha : diff ch 0xffffffffffffff9f < 6
  · rw [decide_eq_true alpha] at pf
    rw [ite_eq_left alpha] at dig
    obtain ⟨t,pt,gt⟩ := at2b61 pf
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gf,ge,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · have v : gpr f 2 = ch.toBitVec.setWidth 64 := by rw [gf,ge,gd]; exact start
      rw [dword,gt,dword,v]; exact dig
  rw [decide_eq_false alpha] at pf
  rw [ite_eq_right alpha] at dig
  obtain ⟨g,pg,gg⟩ := at2b5a pf
  obtain ⟨t,pt,gt⟩ := at2b5f pg
  refine ⟨t,pt,?_,?_⟩
  · intro i free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
  · rw [dword,gt,gg]; exact dig

theorem low (h : Binary.Site code s 0x2b68) (ch : UInt8)
    (value : gpr s 6 = ch.toBitVec.setWidth 64) :
    ∃ t, Cursor code s t 0x2b89 ∧ Keep s t [6,7] ∧ dword t 6 = encoded ch := by
  obtain ⟨a,pa,ga⟩ := at2b68 h.start
  obtain ⟨b,pb,gb,fb⟩ := at2b6b pa
  obtain ⟨c,pc,gc⟩ := at2b6f pb
  have e : (octet a 7).toNat = diff ch 0xffffffffffffffd0 := by
    rw [octet,ga,value]; rfl
  rw [fb,e] at pc
  have dig := digits ch
  have start : gpr c 6 = ch.toBitVec.setWidth 64 := by rw [gc,gb,ga]; exact value
  by_cases num : diff ch 0xffffffffffffffd0 ≤ 9
  · rw [decide_eq_true num] at pc
    rw [ite_eq_left num] at dig
    obtain ⟨d,pd,gd⟩ := at2b71 pc
    obtain ⟨t,pt,gt⟩ := at2b74 pd
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · rw [dword,gt,gd,dword,start]; exact dig
  rw [decide_eq_false num] at pc
  rw [ite_eq_right num] at dig
  obtain ⟨d,pd,gd⟩ := at2b76 pc
  obtain ⟨e,pe,ge,fe⟩ := at2b79 pd
  obtain ⟨f,pf,gf⟩ := at2b7d pe
  have letter : (octet d 7).toNat = diff ch 0xffffffffffffff9f := by
    rw [octet,gd,start]; rfl
  rw [fe,letter] at pf
  by_cases alpha : diff ch 0xffffffffffffff9f < 6
  · rw [decide_eq_true alpha] at pf
    rw [ite_eq_left alpha] at dig
    obtain ⟨t,pt,gt⟩ := at2b86 pf
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gf,ge,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · have v : gpr f 6 = ch.toBitVec.setWidth 64 := by rw [gf,ge,gd]; exact start
      rw [dword,gt,dword,v]; exact dig
  rw [decide_eq_false alpha] at pf
  rw [ite_eq_right alpha] at dig
  obtain ⟨g,pg,gg⟩ := at2b7f pf
  obtain ⟨t,pt,gt⟩ := at2b84 pg
  refine ⟨t,pt,?_,?_⟩
  · intro i free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
  · rw [dword,gt,gg]; exact dig

theorem pair (h : Binary.Site code s 0x2b40)
    (src : ByteSource s (gpr s 1) (hi :: lo :: xs)) :
    ∃ t, Cursor code s t 0x2b89 ∧ Keep s t [2,6,7] ∧
      dword t 2 = encoded hi ∧ dword t 6 = encoded lo := by
  obtain ⟨a,pa,ga⟩ := at2b40 h.start (src.read 0 (by simp))
  have left : gpr a 2 = hi.toBitVec.setWidth 64 := by
    rw [ga]
    change (memLoad s.external (bump (gpr s 1) 0) 8).setWidth 64 = _
    rw [resident8 src.data 0 (by simp)]; rfl
  obtain ⟨b,pb,kb,hb⟩ := high pa.toSite hi left
  have same : gpr b 1 = gpr s 1 := by rw [kb 1 (by decide),ga]; rfl
  have live : ByteSource b (gpr b 1) (hi :: lo :: xs) := by
    rw [same]; exact Controller.UTF8.sameBytes src (pb.mem.trans pa.mem)
  obtain ⟨c,pc,gc⟩ := at2b64 pb (live.read 1 (by simp))
  have right : gpr c 6 = lo.toBitVec.setWidth 64 := by
    rw [gc]
    change (memLoad b.external (bump (gpr b 1) 1) 8).setWidth 64 = _
    rw [resident8 live.data 1 (by simp)]; rfl
  obtain ⟨t,pt,kt,ht⟩ := low pc.toSite lo right
  refine ⟨t,pa.join (pc.join pt),?_,?_,ht⟩
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [kt _ (by simp; exact free.2),gc,setReg,ite_eq_right free.2.1,
      kb _ (by simp; exact ⟨free.1,free.2.1⟩),ga,setReg,ite_eq_right free.1]
  · rw [dword,kt 2 (by decide),gc]; exact hb

omit [StackModel σ] in
theorem controlGuard (h : Binary.Site code s 0x2b89)
    (ha : dword s 2 = encoded hi) (hb : dword s 6 = encoded lo) :
    ∃ t, Cursor code s t (if (control hi lo).isSome then 0x2b96 else 0x2bb5) ∧ Keep s t [6] := by
  obtain ⟨a,pa,ga,fa⟩ := at2b89 h.start
  obtain ⟨b,pb,gb⟩ := at2b8c pa
  rw [fa,ha] at pb
  simp only [ctrl_iff]
  by_cases small : (encoded hi).toNat ≤ 1
  case neg =>
    rw [decide_eq_false small] at pb
    rw [ite_eq_right (fun ok => small ok.1)]
    exact ⟨b,pb,fun _ _ => by rw [gb,ga]⟩
  rw [decide_eq_true small] at pb
  obtain ⟨c,pc,gc,fc⟩ := at2b8e pb
  obtain ⟨d,pd,gd⟩ := at2b90 pc
  have low : dword b 6 = encoded lo := by rw [dword,gb,ga]; exact hb
  rw [fc,low] at pd
  cases sign : (encoded lo).msb
  case true =>
    rw [sign] at pd
    rw [ite_eq_right (by simp)]
    exact ⟨d,pd,fun _ _ => by rw [gd,gc,gb,ga]⟩
  rw [sign] at pd
  obtain ⟨e,pe,ge,fe⟩ := at2b92 pd
  obtain ⟨t,pt,gt⟩ := at2b94 pe
  have hd : dword d 2 = encoded hi := by rw [dword,gd,gc,gb,ga]; exact ha
  have ld : dword d 6 = encoded lo := by rw [dword,gd,gc]; exact low
  rw [fe,hd,ld] at pt
  refine ⟨t,?_,?_⟩
  · by_cases z : encoded lo ||| encoded hi = 0
    · rw [ite_eq_right (fun ok => ok.2.2 z)]
      rw [z,beq_self_eq_true] at pt; exact pt
    rw [ite_eq_left ⟨small,rfl,z⟩]
    rw [beq_eq_false_iff_ne.mpr z] at pt; exact pt
  · intro r free
    have ne : r ≠ 6 := by simpa using free
    rw [gt,ge,setReg,ite_eq_right ne,gd,gc,gb,ga]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
