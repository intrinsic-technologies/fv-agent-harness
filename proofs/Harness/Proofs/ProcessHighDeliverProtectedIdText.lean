import Harness.Proofs.ProcessHighDeliverProtectedIdentify
import Harness.Proofs.ProcessHighDeliverProtectedSitesFrom2d98

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}

variable {acc todo : List Item} {it : Item} {call : Call} {ch : UInt8}

theorem ProtectedIDAt.move (h : ProtectedIDAt s t pc state raw pair items acc call todo fresh)
    (p : PrivateCursor code t u j) (keep : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 6 → gpr u i = gpr t i) :
    ProtectedIDAt s u j state raw pair items acc call todo fresh := by
  have same (i : Reg) (a : i ≠ 1 := by decide) (b : i ≠ 2 := by decide)
      (c : i ≠ 6 := by decide) := keep i a b c
  exact ⟨h.toProtectedGuarded.move p (same 4) (same 5),p.mem.symm ▸ h.check,
    (same 13).trans h.start,(same 14).trans h.ptr,by rw [octet,same 8]; exact h.byte,
    (same 3).trans h.len,(same 12).trans h.batch,(same 0).trans h.index⟩

theorem certPunctuation (h : ProtectedIDAt s t 0x2d84 state raw pair items acc call todo fresh)
    (ok : octet t 2 = 0x5f ∨ octet t 2 = 0x2d) :
    ∃ u, ProtectedIDAt s u 0x2d95 state raw pair items acc call todo fresh ∧ gpr u 1 = gpr t 1 := by
  obtain ⟨a,pa,ga,fa⟩ := step2d84 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2d87 pa
  rw [fa] at pb
  rcases ok with yes | yes
  · rw [yes] at pb
    exact ⟨b,h.move pb (by intros; rw [gb,ga]),by rw [gb,ga]⟩
  rw [yes] at pb
  obtain ⟨c,pc,gc⟩ := step2d89 pb
  obtain ⟨d,pd,gd,fd⟩ := step2d8c pc
  obtain ⟨u,pu,gu⟩ := step2d8f pd
  have eq : dword c 2 = 0x2d := by
    have n : octet b 2 = 0x2d := by rw [octet,gb,ga]; exact yes
    rw [dword,gc,n]; rfl
  rw [fd,eq] at pu
  exact ⟨u,h.move pu (by intro i _ ne _; simp only [gu,gd,gc,gb,ga,setReg,ite_eq_right ne]),
    by rw [gu,gd,gc,gb,ga]; rfl⟩

theorem certAlphabetic (h : ProtectedIDAt s t 0x2d74 state raw pair items acc call todo fresh)
    (ok : ((octet t 2 &&& 0xdf) + 0xbf).toNat < 26 ∨ octet t 2 = 0x5f ∨ octet t 2 = 0x2d) :
    ∃ u, ProtectedIDAt s u 0x2d95 state raw pair items acc call todo fresh ∧ gpr u 1 = gpr t 1 := by
  obtain ⟨a,pa,ga⟩ := step2d74 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2d76 pa
  obtain ⟨c,pc,gc⟩ := step2d7a pb
  obtain ⟨d,pd,gd,fd⟩ := step2d7e pc
  obtain ⟨e,pe,ge⟩ := step2d82 pd
  have l : octet a 6 = octet t 2 := by
    rw [octet,ga,dword]
    change (((gpr t 2).setWidth 32).setWidth 64).setWidth 8 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide)]; rfl
  have m : octet b 6 = octet t 2 &&& 0xdf := by rw [octet,gb,l]; exact narrow _ _
  have n : octet c 6 = (octet t 2 &&& 0xdf) + 0xbf := by rw [octet,gc,m]; exact narrow _ _
  rw [fd,n] at pe
  have he := h.move pe (by intro i _ _ ne; simp only [ge,gd,gc,gb,ga,setReg,ite_eq_right ne])
  have idx : gpr e 1 = gpr t 1 := by rw [ge,gd,gc,gb,ga]; rfl
  by_cases alpha : ((octet t 2 &&& 0xdf) + 0xbf).toNat < 26
  · rw [decide_eq_true alpha] at he
    exact ⟨e,he,idx⟩
  rw [decide_eq_false alpha] at he
  have val : octet e 2 = octet t 2 := by rw [octet,ge,gd,gc,gb,ga]; rfl
  obtain ⟨u,hu,eq⟩ := certPunctuation he (by rw [val]; exact ok.resolve_left alpha)
  exact ⟨u,hu,eq.trans idx⟩

theorem certCharAt (h : ProtectedIDAt s t 0x2d67 state raw pair items acc call todo fresh)
    (pos : gpr t 1 = word i) (lt : i < call.id.length) :
    ∃ u, ProtectedIDAt s u 0x2d95 state raw pair items acc call todo fresh ∧ gpr u 1 = word i := by
  have src := h.check.item.idBytes
  have ok := List.all_eq_true.mp h.check.item.idOk.2 _ (List.getElem_mem lt)
  have low := h.check.item.idRoom
  have small := h.check.item.limit
  have loc : gpr t 14 + (gpr t 1 <<< (0 : Nat)) + 0 = bump (idSource acc) i := by
    rw [h.ptr,pos,BitVec.shiftLeft_zero,noOffset]; rfl
  obtain ⟨a,pa,ga⟩ := step2d67 (PrivateCursor.start h.toSite) (by
    rw [loc,idSource,← bump_add]; exact batchRead h.toWork (by omega))
  obtain ⟨b,pb,gb⟩ := step2d6b pa
  obtain ⟨c,pc,gc,fc⟩ := step2d6e pb
  obtain ⟨d,pd,gd⟩ := step2d72 pc
  have val : octet a 2 = call.id[i].toBitVec := by
    rw [octet,ga,loc,resident8 src.data i lt]; exact narrow _ _
  have n : octet b 6 = call.id[i].toBitVec + 0xd0 := by
    rw [octet,gb]
    change (((gpr a 2 + 0xffffffffffffffd0).setWidth 32).setWidth 64).setWidth 8 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_add _ _ (by decide)]
    rw [← val]; rfl
  rw [fc,n] at pd
  have hd := h.move pd (by intro i _ ne nf; simp only [gd,gc,gb,ga,setReg,ite_eq_right ne,ite_eq_right nf])
  have idx : gpr d 1 = word i := by rw [gd,gc,gb,ga]; exact pos
  by_cases digit : (call.id[i].toBitVec + 0xd0).toNat < 10
  · rw [decide_eq_true digit] at hd
    exact ⟨d,hd,idx⟩
  rw [decide_eq_false digit] at hd
  have eq : octet d 2 = call.id[i].toBitVec := by rw [octet,gd,gc,gb]; exact val
  obtain ⟨u,hu,p⟩ := certAlphabetic hd (by rw [eq]; exact (categories _ ok).resolve_left digit)
  exact ⟨u,hu,p.trans idx⟩

theorem certIdLoop {t : X86.State σ} {i : Nat}
    (h : ProtectedIDAt s t 0x2d67 state raw pair items acc call todo fresh)
    (pos : gpr t 1 = word i) (lt : i < call.id.length) :
    ∃ u, ProtectedIDAt s u 0x2d9d state raw pair items acc call todo fresh := by
  obtain ⟨a,ha,idx⟩ := certCharAt h pos lt
  obtain ⟨b,pb,gb⟩ := step2d95 (PrivateCursor.start ha.toSite)
  obtain ⟨c,pc,gc,fc⟩ := step2d98 pb
  obtain ⟨d,pd,gd⟩ := step2d9b pc
  have len : gpr b 3 = word call.id.length := by rw [gb]; exact ha.len
  have count : gpr b 1 = word (i+1) := by rw [gb,idx]; exact plusOne _
  rw [fc,len,count] at pd
  have hd := ha.move pd (by intro j ne _ _; simp only [gd,gc,gb,setReg,ite_eq_right ne])
  by_cases done : call.id.length = i+1
  · rw [done,beq_self_eq_true] at hd
    exact ⟨d,hd⟩
  have bound : call.id.length ≤ 64 := h.check.item.idOk.1.2
  have ne : (word call.id.length == word (i+1)) = false := by
    rw [beq_eq_false_iff_ne]; intro eq
    have n := congrArg BitVec.toNat eq
    rw [Controller.natWord (by omega),Controller.natWord (by omega)] at n
    exact done n
  rw [ne] at hd
  exact certIdLoop hd (by rw [gd,gc,count]) (by omega)
termination_by call.id.length - i
decreasing_by omega

theorem certCheckID [StackModel σ] (h : ProtectedIDAt s t 0x2d65 state raw pair items acc call todo fresh) :
    ∃ u, ProtectedIDAt s u 0x2daf state raw pair items acc call todo fresh ∧ gpr u 2 = word call.id.length := by
  obtain ⟨a,pa,ga⟩ := step2d65 (PrivateCursor.start h.toSite)
  have ha := h.move pa (by intro j ne _ _; simp only [ga,setReg,ite_eq_right ne])
  obtain ⟨b,hb⟩ := certIdLoop (i := 0) ha (by rw [ga,BitVec.xor_self]; rfl) h.check.item.idOk.1.1
  obtain ⟨c,pc,gc⟩ := step2d9d (PrivateCursor.start hb.toSite)
  obtain ⟨u,pu,gu⟩ := step2da0 pc
  exact ⟨u,hb.move pu (by intro j _ ne _; simp only [gu,gc,setReg,ite_eq_right ne]),
    by rw [gu,gc]; exact hb.len⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
