import Harness.Proofs.ProcessResultsStatFrame
import Harness.Proofs.ProcessResultsStatDispatch
import Harness.Proofs.ProcessResultsEditGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness (literal)

variable {s t : CPU} {mode uid size pc : Nat} {xs : Bytes}

private theorem localWord (h : Progress s t mode uid size pc xs)
    (off n : Nat) (bound : off + n ≤ 0xd0) :
    DataReadable t (stackPtr t + BitVec.ofNat 64 off) n := by
  have space := h.space
  unfold StackRoom at space
  have pos := bump_nat (stackPtr t) off (by omega)
  unfold bump at pos
  exact h.buf.image.read (.inr (by omega))

private theorem readMode (h : Progress s t mode uid size pc xs) :
    DataReadable t (gpr t 5 + (-112#64)) 4 ∧ (modeWord t).toNat = mode := by
  rw [modeWord,h.bp,BitVec.add_assoc]
  exact ⟨localWord h 0x50 4 (by decide),h.fields.modeEq⟩

private theorem readOwner (h : Progress s t mode uid size pc xs) :
    DataReadable t (gpr t 5 + (-108#64)) 4 ∧
      ((memLoad t.external (gpr t 5 + (-108#64)) 32).setWidth 64).toNat = uid := by
  rw [h.bp,BitVec.add_assoc,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  exact ⟨localWord h 0x54 4 (by decide),h.fields.uidEq⟩

private theorem readSize (h : Progress s t mode uid size pc xs) :
    DataReadable t (gpr t 5 + (-104#64)) 8 ∧
      (memLoad t.external (gpr t 5 + (-104#64)) 64).toNat = size := by
  rw [h.bp,BitVec.add_assoc]
  exact ⟨localWord h 0x58 8 (by decide),h.fields.sizeEq⟩

private def kind (mode : Nat) :=
  if decide (mode &&& 0o170000 = 0o40000) then "directory" else "regular file"

private theorem nameMessage {w : BitVec 32} (eq : w.toNat = mode) :
    Message (typeName w) (literal (kind mode)) := by
  have check : ((0xf000#32 &&& w) == 0x4000) = decide (mode &&& 0o170000 = 0o40000) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_and,Nat.and_comm,eq]
    rfl
  unfold typeName kind
  rw [check]
  split
  · exact .directory
  · exact .regular

private theorem kindLen (mode : Nat) :
    0 < (literal (kind mode)).length ∧ (literal (kind mode)).length ≤ 12 := by
  unfold kind
  split <;> decide

private theorem digitVal {w : BitVec 32} (eq : w.toNat = mode) (n : Nat) :
    (digit w n).toNat = mode / 2^n % 8 := by
  rw [digit,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),BitVec.toNat_and,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,eq]
  exact Nat.and_two_pow_sub_one_eq_mod (mode / 2^n) 3

private theorem digitLen (n : Nat) (h : n < 8) : (literal (toString n)).length = 1 := by
  have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem literal_append (a b : String) :
    literal (a ++ b) = literal a ++ literal b :=
  ByteArray.toList_data_append (l := a.toUTF8) (l' := b.toUTF8)

private theorem metadata (mode uid size : Nat) :
    ResultIO.metadata (decide (mode &&& 0o170000 = 0o40000)) (mode % 512) uid size =
      literal (kind mode) ++ literal ", mode 0" ++
      literal (toString (mode / 64 % 8)) ++ literal (toString (mode / 8 % 8)) ++
      literal (toString (mode % 8)) ++ literal ", owner uid " ++ literal (toString uid) ++
      literal ", size " ++ literal (toString size) ++ literal " bytes (you are uid 2)" := by
  simp only [ResultIO.metadata,literal_append,kind,
    show mode % 512 / 64 % 8 = mode / 64 % 8 by omega,
    show mode % 512 / 8 % 8 = mode / 8 % 8 by omega,
    show mode % 512 % 8 = mode % 8 by omega]

theorem permissions
    (h : Progress s t mode uid size 0x1b6a []) :
    ∃ b, Progress s b mode uid size 0x1be6 (literal (kind mode) ++ literal ", mode 0" ++
      literal (toString (mode / 64 % 8)) ++ literal (toString (mode / 8 % 8)) ++
      literal (toString (mode % 8))) := by
  obtain ⟨pos,len⟩ := kindLen mode
  have mlen : (literal ", mode 0").length = 8 := by decide
  obtain ⟨a,p⟩ := args1b93 h.site (readMode h).1
  obtain ⟨u,call⟩ := call1b93 p.path.toSite (h.push p)
  obtain ⟨b,hb⟩ := h.message p (nameMessage (readMode h).2) call (by decide)
    (by decide) (by simp only [List.length_nil]; omega)
  simp only [List.nil_append] at hb
  obtain ⟨c,q⟩ := args1ba2 hb.site (hb.ptr (by decide))
  obtain ⟨v,call2⟩ := call1ba2 q.path.toSite (hb.push q)
  obtain ⟨d,hd⟩ := hb.message q .mode call2 (by decide) (by omega) (by omega)
  obtain ⟨e,re⟩ := readMode hd
  obtain ⟨a1,p1,width1⟩ := args1bb8 hd.site (hd.ptr (by decide)) e
  obtain ⟨u1,call3⟩ := call1bb8 p1.path.toSite (hd.push p1)
  have eq1 : (digit (modeWord d) 6).toNat = mode / 64 % 8 := digitVal re 6
  have l1 := digitLen (mode / 64 % 8) (by omega)
  obtain ⟨f,hf⟩ := hd.octal p1 width1 call3 (by decide)
    (by rw [eq1]; omega) (by rw [List.length_append]; omega)
    (by rw [eq1,List.length_append]; omega)
  rw [eq1] at hf
  obtain ⟨g,rg⟩ := readMode hf
  obtain ⟨a2,p2,width2⟩ := args1bce hf.site (hf.ptr (by decide)) g
  obtain ⟨u2,call4⟩ := call1bce p2.path.toSite (hf.push p2)
  have eq2 : (digit (modeWord f) 3).toNat = mode / 8 % 8 := digitVal rg 3
  have l2 := digitLen (mode / 8 % 8) (by omega)
  obtain ⟨i,hi⟩ := hf.octal p2 width2 call4 (by decide)
    (by rw [eq2]; omega) (by simp only [List.length_append]; omega)
    (by rw [eq2]; simp only [List.length_append]; omega)
  rw [eq2] at hi
  obtain ⟨j,rj⟩ := readMode hi
  obtain ⟨a3,p3,width3⟩ := args1be1 hi.site (hi.ptr (by decide)) j
  obtain ⟨u3,call5⟩ := call1be1 p3.path.toSite (hi.push p3)
  have eq3 : (digit (modeWord i) 0).toNat = mode % 8 := by rw [digitVal rj]; simp
  have l3 := digitLen (mode % 8) (by omega)
  obtain ⟨k,hk⟩ := hi.octal p3 width3 call5 (by decide)
    (by rw [eq3]; omega) (by simp only [List.length_append]; omega)
    (by rw [eq3]; simp only [List.length_append]; omega)
  rw [eq3] at hk
  exact ⟨k,hk⟩

private theorem ending (last : Edit.GuardedTail) (h : Progress s t mode uid size 0x1c1b xs)
    (pos : 0 < xs.length) (small : xs.length ≤ 100) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate s u ∧ Output s u (true, xs ++ literal " bytes (you are uid 2)") := by
  obtain ⟨a,path,regs⟩ := suffixPointer h.site
  have sp : stackPtr a = stackPtr t := by change gpr a 4 = _; rw [regs]; rfl
  have buf := h.buf.same path.mem
  have text := Message.uid.source buf.image
  obtain ⟨u,trace,out⟩ := last (src := 0x100003072) (bs := literal " bytes (you are uid 2)")
    path.toSite buf (by rw [ToolsShared.Room,sp]; exact h.room)
    (by rw [regs]; exact h.ptr (by decide)) (by rw [regs]; rfl)
    (by decide) (by decide) text.src.data text.clean pos (by omega)
    (by have len : (literal " bytes (you are uid 2)").length = 22 := by decide
        omega)
  exact ⟨u,(h.route.join (guardedLocal path.route)).join trace,
    out.earlier (h.toSavedSlots.trans (.same sp path.mem))⟩

theorem success (num : Decimal.GuardedUnsigned)
    (bound : ∀ v : Word, (literal (toString v.toNat)).length ≤ 20)
    (last : Edit.GuardedTail) : Success := by
  intro s mode uid size site room space bp buf fields
  have beginAt : Progress s s mode uid size 0x1b6a [] :=
    ⟨.same rfl rfl,.nil _,site,room,space,bp,fields,buf,
      fun ne => False.elim (ne rfl)⟩
  obtain ⟨b,hb⟩ := permissions beginAt
  have first := kindLen mode
  have mlen : (literal ", mode 0").length = 8 := by decide
  have olen : (literal ", owner uid ").length = 12 := by decide
  have slen : (literal ", size ").length = 7 := by decide
  have l1 := digitLen (mode / 64 % 8) (by omega)
  have l2 := digitLen (mode / 8 % 8) (by omega)
  have l3 := digitLen (mode % 8) (by omega)
  obtain ⟨a,p⟩ := args1bf0 hb.site (hb.ptr (by decide))
  obtain ⟨u,call⟩ := call1bf0 p.path.toSite (hb.push p)
  obtain ⟨c,hc⟩ := hb.message p .owner call (by decide)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  obtain ⟨rd,uidVal⟩ := readOwner hc
  have uidLen := bound ((memLoad c.external (gpr c 5 + (-108#64)) 32).setWidth 64)
  obtain ⟨a1,p1⟩ := args1bfb hc.site (hc.ptr (by decide)) rd
  obtain ⟨u1,call1⟩ := call1bfb p1.path.toSite (hc.push p1)
  obtain ⟨d,hd⟩ := hc.decimal num p1 call1 (by decide) (by simp only [List.length_append]; omega)
  rw [uidVal] at hd uidLen
  obtain ⟨a2,p2⟩ := args1c0a hd.site (hd.ptr (by decide))
  obtain ⟨u2,call2⟩ := call1c0a p2.path.toSite (hd.push p2)
  obtain ⟨e,he⟩ := hd.message p2 .size call2 (by decide)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  obtain ⟨re,sizeVal⟩ := readSize he
  have sizeLen := bound (memLoad e.external (gpr e 5 + (-104#64)) 64)
  obtain ⟨a3,p3⟩ := args1c16 he.site (he.ptr (by decide)) re
  obtain ⟨u3,call3⟩ := call1c16 p3.path.toSite (he.push p3)
  obtain ⟨f,hf⟩ := he.decimal num p3 call3 (by decide) (by simp only [List.length_append]; omega)
  rw [sizeVal] at hf sizeLen
  rw [metadata]
  exact ending last hf (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)

end JobChannel.HTTPS.Agent.ProcessResults.Stat
