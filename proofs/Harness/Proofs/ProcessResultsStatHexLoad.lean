import Harness.Proofs.ProcessResultsStatHexStore
import Harness.Proofs.ToolsSharedLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3800000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord octet_wide)
open _root_.JobChannel.Harness (literal)

variable {s t : CPU} {xs : Bytes}

private def ascii (n : Nat) : UInt8 := (48 + n).toUInt8

private theorem digitText (n : Nat) (low : n < 8) : literal (toString n) = [ascii n] := by
  have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem table (h : Loaded s.external) (n : Nat) (low : n < 8) :
    DataReadable s (bump 0x100003420 n) 1 ∧
      memLoad s.external (bump 0x100003420 n) 8 = (ascii n).toBitVec := by
  have src : Binary.ByteSource s 0x100003420 [48,49,50,51,52,53,54,55] :=
    readOnly (xs := [48,49,50,51,52,53,54,55]) h 0x420 (by decide) (by decide +kernel)
  refine ⟨src.read n low,?_⟩
  have v := byte_load (src.data n low)
  have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact v

private theorem mask (v : Word) (low : v.toNat < 8) :
    (v.setWidth 32 &&& 15).setWidth 64 = v := by
  rw [← BitVec.toNat_inj,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_and,BitVec.toNat_setWidth]
  change v.toNat % 2^32 &&& (2^4 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem index (h : Binary.Site region s 0x14ff) (one : gpr s 2 = 1)
    (low : (gpr s 6).toNat < 8) :
    ∃ t, ToolsTrace.Cursor region s t 0x1537 ∧ gpr t 0 = 1 ∧
      gpr t 2 = 0x100003420 ∧ gpr t 10 = gpr s 6 ∧ Keep s t [0,1,2,8,9,10] := by
  obtain ⟨a,pa,ga⟩ := pc14ff h.tracked
  obtain ⟨b,pb,gb⟩ := pc1501 pa
  obtain ⟨c,pc,gc⟩ := pc1508 pb
  obtain ⟨d,pd,gd⟩ := pc150b pc
  have width : gpr d 0 = 1 := by rw [gd,gc,gb,ga,dword,one]; rfl
  obtain ⟨e,pe,ge⟩ := pc1521 pd
  obtain ⟨f,pf,gf⟩ := pc1525 pe
  obtain ⟨g,pg,gg⟩ := pc152d pf
  have zero : shiftCount 64 (octet g 1) = 0 := by
    rw [octet,gg,gf,ge,width]; rfl
  have src : gpr g 10 = gpr s 6 := by rw [gg,gf,ge,gd,gc,gb,ga]; rfl
  obtain ⟨i,pi,gi⟩ := pc1530 pg
  obtain ⟨t,pt,gt⟩ := pc1533 pi
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · rw [gt,gi,gg,gf,ge]; exact width
  · rw [gt,gi,gg,gf,ge,gd,gc,gb]; rfl
  · have v : gpr i 10 = gpr s 6 := by rw [gi,src,zero,BitVec.ushiftRight_zero]; rfl
    rw [gt,dword,v]; exact mask _ low
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [gt,gi,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2.1,
      ite_eq_right ne.2.2.2.1,ite_eq_right ne.2.2.2.2.1,ite_eq_right ne.2.2.2.2.2]

private theorem capacity (h : Binary.Site region s 0x1537) (buf : PartialReply s xs)
    (ptr : gpr s 7 = 0x10000c000) (small : xs.length < 16384) :
    ∃ t, ToolsTrace.Cursor region s t 0x1553 ∧ gpr t 1 = word xs.length ∧
      gpr t 3 ≠ 0 ∧ Keep s t [1,3,11,14] := by
  obtain ⟨a,pa,ga⟩ := pc1537 h.tracked (buf.image.read (by rw [ptr]; unfold Area; decide))
  have a7 : gpr a 7 = 0x10000c000 := by rw [ga]; exact ptr
  have live := (buf.same pa.mem).image
  obtain ⟨b,pb,gb⟩ := pc153b pa (live.read (by rw [a7]; unfold Area; decide))
  have count : gpr b 1 = word xs.length := by rw [gb,ga,ptr]; exact buf.count
  have cap : gpr b 11 = 0x4001 := by rw [gb,pa.mem,a7]; exact buf.cap
  obtain ⟨c,pc,gc⟩ := pc153f pb
  obtain ⟨d,pd,gd⟩ := pc1543 pc
  obtain ⟨e,pe,ge⟩ := pc1546 pd
  obtain ⟨f,pf,gf⟩ := pc1549 pe
  obtain ⟨g,pg,gg,cmp⟩ := pc154c pf
  have f11 : gpr f 11 = 0x4001 := by rw [gf,ge,gd,gc]; exact cap
  have f14 : gpr f 14 = word (xs.length+1) := by
    rw [gf,ge,gd,gc,count]; exact Controller.successor _
  have free : (gpr f 3).toNat = 16384 - xs.length := by
    rw [gf,ge,gd,gc]
    change (~~~(gpr b 1) + gpr b 11).toNat = _
    rw [cap,count,BitVec.toNat_add,BitVec.toNat_not,natWord (by omega),
      show (0x4001 : Word).toNat = 16385 by rfl]
    omega
  have enough : cond g 6 = false := by
    rw [cmp,f11,f14,natWord (by omega),show (0x4001 : Word).toNat = 16385 by rfl,
      decide_eq_false (by omega)]
  obtain ⟨t,pt,gt⟩ := pc154f pg enough
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [gt,gg,gf,ge,gd,gc]; exact count
  · rw [gt,gg]
    change gpr f 3 ≠ 0
    intro bad
    rw [bad] at free
    change 0 = 16384 - xs.length at free
    omega
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [gt,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,
      ite_eq_right ne.2.2.1,ite_eq_right ne.2.2.2]

private theorem lookup (h : Binary.Site region s 0x1553) (buf : PartialReply s xs)
    (ptr : gpr s 7 = 0x10000c000) (small : xs.length < 16384)
    (one : gpr s 0 = 1) (base : gpr s 2 = 0x100003420) (low : (gpr s 10).toNat < 8)
    (count : gpr s 1 = word xs.length) (free : gpr s 3 ≠ 0) :
    ∃ t, ToolsTrace.Cursor region s t 0x1590 ∧ Copy t xs (ascii (gpr s 10).toNat) ∧
      Keep s t [1,3,10,11] := by
  have addZero (x : Word) : x + 0 = x := BitVec.add_zero x
  have addr : gpr s 10 + (gpr s 2 <<< 0) + 0 = bump 0x100003420 (gpr s 10).toNat := by
    rw [base,BitVec.shiftLeft_zero,addZero,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  obtain ⟨rd,v⟩ := table buf.image _ low
  obtain ⟨a,pa,ga⟩ := pc1553 h.tracked (by rw [addr]; exact rd)
  rw [addr,v] at ga
  obtain ⟨b,pb,gb⟩ := pc1558 pa
  obtain ⟨c,pc,gc,empty⟩ := pc155e pb
  have space : cond c 4 = false := by
    rw [empty,gb,ga]
    change (gpr s 3 == 0) = false
    exact beq_eq_false_iff_ne.mpr free
  obtain ⟨d,pd,gd⟩ := pc1561 pc space
  obtain ⟨e,pe,ge,nz⟩ := pc1563 pd
  obtain ⟨f,pf,gf⟩ := pc1566 pe (by rw [nz,gd,gc,gb]; rfl)
  have f7 : gpr f 7 = 0x10000c000 := by rw [gf,ge,gd,gc,gb,ga]; exact ptr
  have f1 : gpr f 1 = word xs.length := by rw [gf,ge,gd,gc,gb,ga]; exact count
  obtain ⟨g,pg,gg⟩ := pc157f pf ((buf.same pf.mem).image.read (by rw [f7]; unfold Area; decide))
  have dst : gpr g 1 = bump replyBufferAddr xs.length := by
    rw [gg,f1,f7,pf.mem,addZero,buf.pointer]
    exact BitVec.add_comm (word xs.length) replyBufferAddr
  obtain ⟨i,pi,gi⟩ := pc1582 pg
  obtain ⟨t,pt,gt⟩ := pc1584 pi
  refine ⟨t,pt,⟨pt.toSite,buf.same pt.mem,small,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [gt,gi,gg]; exact f7
  · rw [gt,gi]; exact dst
  · rw [gt,gi,BitVec.xor_self]; rfl
  · rw [gt,gi,gg,gf,ge,gd,gc,gb]; rfl
  · rw [gt,gi,gg,gf,ge,gd,gc,gb,ga]; exact one
  · rw [octet,gt,gi,gg,gf,ge,gd,gc,gb,ga]
    exact octet_wide _
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [gt,gi,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,
      ite_eq_right ne.2.2.1,ite_eq_right ne.2.2.2]

structure Formatted (s t : CPU) (xs : Bytes) : Prop where
  path : ToolsTrace.LocalPath region s t
  site : Binary.Site region t 0x15a1
  buf : PartialReply t (xs ++ literal (toString (gpr s 6).toNat))
  frame : Changed s.external t.external updates
  keep : Keep s t [0,1,2,3,8,9,10,11,14]

theorem format (h : Binary.Site region s 0x14ff) (buf : PartialReply s xs)
    (ptr : gpr s 7 = 0x10000c000) (small : xs.length < 16384)
    (one : gpr s 2 = 1) (low : (gpr s 6).toNat < 8) :
    ∃ t, Formatted s t xs := by
  obtain ⟨a,pa,wa,base,digit,ka⟩ := index h one low
  obtain ⟨b,pb,count,free,kb⟩ := capacity pa.toSite (buf.same pa.mem)
    ((ka 7 (by decide)).trans ptr) small
  have b10 := (kb 10 (by decide)).trans digit
  obtain ⟨c,pc,hc,kc⟩ := lookup pb.toSite (buf.same (pb.mem.trans pa.mem))
    ((kb 7 (by decide)).trans ((ka 7 (by decide)).trans ptr)) small
    ((kb 0 (by decide)).trans wa) ((kb 2 (by decide)).trans base)
    (by rw [b10]; exact low) count free
  obtain ⟨t,out⟩ := copy hc
  refine ⟨t,((pa.route.join pb.route).join pc.route).join out.path,out.site,?_,?_,?_⟩
  · rw [digitText _ low,← b10]; exact out.buf
  · rw [← pa.mem,← pb.mem,← pc.mem]; exact out.frame
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rcases ne with ⟨a0,a1,a2,a3,a8,a9,a10,a11,a14⟩
    rw [out.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨a0,a3⟩),
      kc j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨a1,a3,a10,a11⟩),
      kb j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨a1,a3,a11,a14⟩),
      ka j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨a0,a1,a2,a8,a9,a10⟩)]

end JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
