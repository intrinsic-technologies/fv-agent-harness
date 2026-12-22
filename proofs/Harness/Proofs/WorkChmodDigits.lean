import Harness.Proofs.WorkChmodGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ProcessResults Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsElf (modeGuardCode modeGuardFound octalCode octalFound goodMode modeBounds octalArithmetic)
open Controller (word natWord)

variable {s t u : CPU} {xs : Bytes}

variable {x : UInt8} {ptr : Word} {n : Nat}

private theorem test (site : Binary.Site octalCode s 0x1f60) (cur : octet s 1 = x.toBitVec) :
    ∃ t, ToolsTrace.Cursor octalCode s t
      (if 48 ≤ x ∧ x ≤ 55 then 0x1f6d else 0x2009) ∧
      gpr t 0 = gpr s 0 ∧ octet t 1 = x.toBitVec ∧ gpr t 2 = gpr s 2 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at1f60 site.tracked
  obtain ⟨b,pb,eb,flag⟩ := at1f63 pa
  obtain ⟨t,pt,et⟩ := at1f67 pb
  have byte : octet a 6 =
      (((gpr s 1 + (-56#64)).setWidth 32).setWidth 64).setWidth 8 := by
    rw [octet,ea]; rfl
  simp only [flag,byte,decide_eq_true_eq,octalArithmetic,ite_not] at pt
  have range : (48 ≤ (octet s 1).toNat ∧ (octet s 1).toNat ≤ 55) ↔
      48 ≤ x ∧ x ≤ 55 := by
    rw [cur]
    exact (show ∀ b : UInt8, (48 ≤ b.toBitVec.toNat ∧ b.toBitVec.toNat ≤ 55) ↔
      48 ≤ b ∧ b ≤ 55 by decide) x
  change ToolsTrace.Cursor octalCode s t
    (if 48 ≤ (octet s 1).toNat ∧ (octet s 1).toNat ≤ 55 then 0x1f6d else 0x2009) at pt
  simp only [range] at pt
  refine ⟨t,pt,?_⟩
  have sp : stackPtr t = stackPtr s := by
    change gpr t 4 = _
    rw [et,eb,ea]; rfl
  unfold octet
  rw [et,eb,ea]
  exact ⟨rfl,cur,rfl,sp,rfl⟩

private theorem accumulate (v : Word) (same : v.toNat % 512 = n % 512)
    (ok : 48 ≤ x ∧ x ≤ 55) :
    (((((x.toBitVec + 208).setWidth 32).setWidth 64 + (v <<< 3) + 0).setWidth 32).setWidth
      64).toNat % 512 = (8*n + (x.toNat - 48)) % 512 := by
  have sub : (x.toBitVec + 208).toNat = x.toNat - 48 := by
    rw [BitVec.toNat_add,UInt8.toNat_toBitVec,show (208 : BitVec 8).toNat = 208 from rfl]
    have bounds : 48 ≤ x.toNat ∧ x.toNat ≤ 55 := ⟨ok.1,ok.2⟩
    omega
  have low32 (a : Nat) : a % 2^32 % 512 = a % 512 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have low64 (a : Nat) : a % 2^64 % 512 = a % 512 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have zero (a : Word) : a + 0 = a := BitVec.add_zero a
  rw [zero,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_setWidth,sub,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp only [low64,low32]
  change ((x.toNat - 48) % 2^32 % 2^64 + (v.toNat * 8) % 2^64) % 512 = _
  rw [Nat.add_mod,low64,low32,low64,Nat.mul_mod v.toNat 8,same,
    Nat.add_comm (8*n),Nat.add_mod (x.toNat - 48) (8*n),Nat.mul_comm 8 n,Nat.mul_mod n 8]

private theorem multiply (site : Binary.Site octalCode s 0x1f6d)
    (cur : octet s 1 = x.toBitVec) (ok : 48 ≤ x ∧ x ≤ 55)
    (same : (gpr s 2).toNat % 512 = n % 512) :
    ∃ t, ToolsTrace.Cursor octalCode s t 0x1f76 ∧ gpr t 0 = gpr s 0 ∧
      (gpr t 2).toNat % 512 = (8*n + (x.toNat - 48)) % 512 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at1f6d site.tracked
  obtain ⟨b,pb,eb⟩ := at1f70 pa
  obtain ⟨t,pt,et⟩ := at1f73 pb
  have digit : octet a 1 = x.toBitVec + 208 := by
    rw [octet,ea,cur]
    exact setWidth_mergeGPR8 _ _
  refine ⟨t,pt,?_⟩
  have sp : stackPtr t = stackPtr s := by
    change gpr t 4 = _
    rw [et,eb,ea]; rfl
  rw [et,eb,digit,ea]
  exact ⟨rfl,accumulate _ same ok,sp,rfl⟩

private theorem advance (site : Binary.Site octalCode s 0x1f76)
    (src : CStringAt s (gpr s 0) xs) :
    ∃ t, ToolsTrace.Cursor octalCode s t (if xs.isEmpty then 0x1f80 else 0x1f60) ∧
      gpr t 0 = gpr s 0 + 1 ∧ octet t 1 = (xs.headD 0).toBitVec ∧ gpr t 2 = gpr s 2 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨read,val⟩ := stringByte src
  obtain ⟨a,pa,ea⟩ := at1f76 site.tracked read
  obtain ⟨b,pb,eb⟩ := at1f79 pa
  obtain ⟨c,pc,ec,flag⟩ := at1f7c pb
  obtain ⟨t,pt,et⟩ := at1f7e pc
  have byte : octet b 1 = (xs.headD 0).toBitVec := by
    rw [octet,eb,ea,val]
    exact Controller.octet_wide _
  have zero : ((xs.headD 0).toBitVec == 0) = xs.isEmpty := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have nz : x ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,show (x.toBitVec == 0) = decide (x = 0) from
        (show ∀ b : UInt8, (b.toBitVec == 0) = decide (b = 0) by decide) _,decide_eq_false nz]
      rfl
  rw [flag,byte,zero] at pt
  have cursor : ToolsTrace.Cursor octalCode s t (if xs.isEmpty then 0x1f80 else 0x1f60) := by
    cases h : xs.isEmpty <;> rw [h] at pt <;> exact pt
  refine ⟨t,cursor,?_,?_,?_⟩
  · rw [et,ec,eb,ea]; rfl
  · rw [octet,et,ec]; exact byte
  · have sp : stackPtr t = stackPtr s := by
      change gpr t 4 = _
      rw [et,ec,eb,ea]; rfl
    rw [et,ec,eb,ea]
    exact ⟨rfl,sp,rfl⟩

def valid (xs : Bytes) : Bool := xs.all fun d => 48 ≤ d && d ≤ 55
def value (xs : Bytes) (n : Nat) : Nat :=
  (xs.foldl (fun acc d => 8*acc + (d.toNat - 48)) n) % 512

private theorem loop (xs : Bytes) {n : Nat}
    (site : Binary.Site octalCode s (if xs.isEmpty then 0x1f80 else 0x1f60))
    (src : CStringAt s ptr xs) (ptrEq : gpr s 0 = ptr + 1)
    (cur : octet s 1 = (xs.headD 0).toBitVec)
    (acc : (gpr s 2).toNat % 512 = n % 512) :
    ∃ t, ToolsTrace.Cursor octalCode s t (if valid xs then 0x1f80 else 0x2009) ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 ∧
      (valid xs = true → (gpr t 2).toNat % 512 = value xs n) := by
  induction xs generalizing ptr s n with
  | nil => exact ⟨s,site.tracked,rfl,rfl,fun _ => acc⟩
  | cons x xs ih =>
    change Binary.Site octalCode s 0x1f60 at site
    change octet s 1 = x.toBitVec at cur
    obtain ⟨a,pa,va,byte,na,sa,ba⟩ := test site cur
    have cons : valid (x::xs) = (decide (48 ≤ x ∧ x ≤ 55) && valid xs) := by
      simp [valid,Bool.and_assoc]
    by_cases ok : 48 ≤ x ∧ x ≤ 55
    · rw [ite_eq_left ok] at pa
      obtain ⟨b,pb,vb,nb,sb,bb⟩ := multiply (n := n) pa.toSite byte ok (by rw [na]; exact acc)
      have tail : CStringAt b (gpr b 0) xs := by
        rw [vb,va,ptrEq]
        exact stringNext src (pb.mem.trans pa.mem)
      obtain ⟨c,pc,vc,cur',nc,sc,bc⟩ := advance pb.toSite tail
      obtain ⟨t,pt,st,bt,nt⟩ := ih (n := 8*n + (x.toNat - 48)) pc.toSite
        ⟨Controller.UTF8.sameBytes tail.src pc.mem,tail.clean⟩ vc cur' (by rw [nc]; exact nb)
      rw [cons,decide_eq_true ok,Bool.true_and]
      exact ⟨t,pa.join (pb.join (pc.join pt)),st.trans (sc.trans (sb.trans sa)),
        bt.trans (bc.trans (bb.trans ba)),nt⟩
    · rw [ite_eq_right ok] at pa
      rw [cons,decide_eq_false ok,Bool.false_and]
      exact ⟨a,pa,sa,ba,by intro h; contradiction⟩

theorem digits (site : Binary.Site octalCode s 0x1f4c)
    (src : CStringAt s 0x100030210 xs) (cur : octet s 1 = (xs.headD 0).toBitVec)
    (nonempty : 0 < xs.length) :
    ∃ t, ToolsTrace.Cursor octalCode s t (if valid xs then 0x1f80 else 0x2009) ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 ∧
      (valid xs = true → (gpr t 2).toNat % 512 = value xs 0) := by
  obtain ⟨a,pa,ea⟩ := at1f4c site.tracked
  obtain ⟨b,pb,eb,flag⟩ := at1f4e pa
  obtain ⟨c,pc,ec⟩ := at1f50 pb
  have first : octet a 1 = (xs.headD 0).toBitVec := by rw [octet,ea]; exact cur
  have nz : xs.headD 0 ≠ 0 := by
    cases xs with
    | nil => simp at nonempty
    | cons x tail => exact fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
  rw [flag,first,show ((xs.headD 0).toBitVec == 0) = decide (xs.headD 0 = 0) from
    (show ∀ b : UInt8, (b.toBitVec == 0) = decide (b = 0) by decide) _,decide_eq_false nz] at pc
  obtain ⟨d,pd,ed⟩ := at1f52 pc
  obtain ⟨e,pe,ee⟩ := at1f59 pd
  have dead : xs.isEmpty = false := by
    cases xs with
    | nil => simp at nonempty
    | cons => rfl
  obtain ⟨t,pt,sp,bp,acc⟩ := loop xs (n := 0) (ptr := 0x100030210)
    (by rw [dead]; exact pe.toSite) ⟨Controller.UTF8.sameBytes src.src pe.mem,src.clean⟩
    (by rw [ee,ed]; rfl) (by rw [octet,ee,ed,ec,eb]; exact first)
    (by rw [ee,ed,ec,eb,ea,BitVec.xor_self]; rfl)
  refine ⟨t,pe.join pt,?_,?_,acc⟩
  · rw [sp]; change gpr e 4 = _
    rw [ee,ed,ec,eb,ea]; rfl
  · rw [bp,ee,ed,ec,eb,ea]; rfl

end JobChannel.HTTPS.Agent.WorkChmod
