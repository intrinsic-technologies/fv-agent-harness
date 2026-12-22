import Kernel.Proofs.NicBarPayloadGuard
import Kernel.Proofs.EntryRestoreNicLinkEarly
import Kernel.Proofs.EntryRestoreStringClock

namespace Kernel.Proofs.Direct.NicBar.LinkChecks
open X86 X86.Helpers X86.Machine X86Proofs
open EntryRestore.Nic.Link
open LoaderBoundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {p reject payload other : Addr} {n : Nat} {Q : View → Prop}
  {r : Regs} {f : Addr} {m : Ram}

theorem rangeGuard (h : Sites p reject payload other) (small : r[9].toNat < 65536)
    (cont : ∀ f', Direction.Guard n ⟨if 4 < r[9].toNat then reject else p+7,r,f',m⟩ Q) :
    Direction.Guard (n+2) ⟨p,r,f,m⟩ Q := by
  refine .issue (Direction.mark _ _ _ (payloadSite h.rangeCmp (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Direction.Guard (n+1) ⟨p+5,r,(cmpSpec (r[9].setWidth 16) 4).store f,m⟩ _
  refine Direction.Checked.NicExec.GuardCert.jcc
    (Direction.mark _ _ _ (payloadSite h.above (by decide) (by decide)) (fun _ _ => rfl))
    reject (p+7) h.rangeTarget (by rw [BitVec.add_assoc]; rfl)
    h.rejectLow rfl ?_
  have val : (r[9].setWidth 16).toNat = r[9].toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,val,decide_eq_true_eq]
  exact cont _

theorem maskGuard (h : Sites p reject payload other) (small : r[9].toNat < 5)
    (cont : ∀ f', Direction.Guard n ⟨if enabled r[13] r[9] then p+19 else reject,copied r,f',m⟩ Q) :
    Direction.Guard (n+4) ⟨p+7,r,f,m⟩ Q := by
  refine .issue (Direction.mark _ _ _ (payloadSite h.copy (by decide) (by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Direction.Guard (n+3) ⟨p+7+4,Vector.set r 8 (((r[9].setWidth 16).setWidth 32).setWidth 64),f,m⟩ _
  have val : ((r[9].setWidth 16).setWidth 32).setWidth 64 = r[9] := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  rw [val]
  refine .issue (Direction.mark _ _ _ (payloadSite h.clear (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let old := ((Vector.set r 8 r[9])[6]).setWidth 32
  let ff := (xorSpec (oracleBit q.oracle) old old).2.store f
  change Direction.Guard (n+2) ⟨p+7+4+2,Vector.set (Vector.set r 8 r[9]) 6
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),ff,m⟩ _
  rw [Form.xor_self]
  change Direction.Guard (n+2) ⟨p+7+4+2,copied r,ff,m⟩ _
  refine .issue (Direction.mark _ _ _ (payloadSite h.bit (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun t => ?_
  let u := fun i => oracleBit (oracleSkip t.oracle i)
  change Direction.Guard (n+1) ⟨p+7+4+2+4,copied r,(btSpec u (StatusFlags.ofRFLAGS ff)
    ((copied r)[13].setWidth 32) ((copied r)[8].setWidth 32)).store ff,m⟩ _
  refine Direction.Checked.NicExec.GuardCert.jcc
    (Direction.mark _ _ _ (payloadSite h.absent (by decide) (by decide)) (fun _ _ => rfl))
    reject (p+19) h.bitTarget
    (by simp only [BitVec.add_assoc]; rfl) h.rejectLow rfl ?_
  have sel : condHolds 3 (btSpec u (StatusFlags.ofRFLAGS ff)
      ((copied r)[13].setWidth 32) ((copied r)[8].setWidth 32)) = !enabled r[13] r[9] := by
    rw [show (copied r)[13] = r[13] by simp [copied],
      show (copied r)[8] = r[9] by simp [copied]]
    rfl
  have flip : (if !enabled r[13] r[9] then reject else p+19) =
      (if enabled r[13] r[9] then p+19 else reject) := by
    cases enabled r[13] r[9] <;> rfl
  simp only [StatusFlags.ofRFLAGS_store,sel,flip]
  exact cont _

theorem oneGuard (h : Sites p reject payload other) (small : r[9].toNat < 5)
    (cont : ∀ f', Direction.Guard n ⟨if r[9] = 1 then reject else p+26,copied r,f',m⟩ Q) :
    Direction.Guard (n+2) ⟨p+19,copied r,f,m⟩ Q := by
  refine .issue (Direction.mark _ _ _ (payloadSite h.oneCmp (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Direction.Guard (n+1) ⟨p+19+5,copied r,(cmpSpec ((copied r)[9].setWidth 16) 1).store f,m⟩ _
  refine Direction.Checked.NicExec.GuardCert.jcc
    (Direction.mark _ _ _ (payloadSite h.equal (by decide) (by decide)) (fun _ _ => rfl))
    reject (p+26) h.oneTarget
    (by simp only [BitVec.add_assoc]; rfl) h.rejectLow rfl ?_
  have eq : (copied r)[9].setWidth 16 = 1 ↔ r[9] = 1 := by
    have rw9 : (copied r)[9] = r[9] := by simp [copied]
    rw [rw9]
    constructor
    · intro h9
      have hn := congrArg BitVec.toNat h9
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.reduceToNat] at *
      omega
    · intro h9; rw [h9]; rfl
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq,eq]
  exact cont _

theorem zeroGuard (h : Sites p reject payload other) (small : r[9].toNat < 5)
    (cont : ∀ f', Direction.Guard n ⟨if r[9] = 0 then p+31 else other,copied r,f',m⟩ Q) :
    Direction.Guard (n+2) ⟨p+26,copied r,f,m⟩ Q := by
  refine .issue (Direction.mark _ _ _ (payloadSite h.zeroTest (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let v := (copied r)[8].setWidth 32
  let af := oracleBit q.oracle
  change Direction.Guard (n+1) ⟨p+26+3,copied r,(testSpec af v v).store f,m⟩ _
  refine Direction.Checked.NicExec.GuardCert.jcc
    (Direction.mark _ _ _ (payloadSite h.nonzero (by decide) (by decide)) (fun _ _ => rfl))
    other (p+31) h.otherTarget
    (by simp only [BitVec.add_assoc]; rfl) h.otherLow rfl ?_
  have eq : v = 0 ↔ r[9] = 0 := by
    have rw8 : (copied r)[8] = r[9] := by simp [copied]
    unfold v
    rw [rw8]
    constructor
    · intro hv
      have hn := congrArg BitVec.toNat hv
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.reduceToNat] at *
      omega
    · intro hv; rw [hv]; rfl
  have sel : condHolds 5 (testSpec af v v) = !(v == 0) := by
    change (!(v &&& v == 0)) = _
    rw [BitVec.and_self]
  simp only [StatusFlags.ofRFLAGS_store,sel,Bool.not_eq_true',beq_eq_false_iff_ne,
    ne_eq,eq,ite_not]
  exact cont _

theorem shiftGuard (h : Sites p reject payload other)
    (cont : ∀ f', Q ⟨payload,Vector.set (copied r) 7 (EntryRestore.Nic.Link.scaled r[7]),f',m⟩) :
    Direction.Guard 1 ⟨p+31,copied r,f,m⟩ Q := by
  refine .issue (Direction.mark _ _ _ (payloadSite h.scale (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun q => .done ?_
  let g := ((PrepPci.shl32 0xe7 6).eval ⟨p+31,copied r,f,m⟩ q).flags
  change Q ⟨p+31+3,Vector.set (copied r) 7 (EntryRestore.Nic.Link.scaled (copied r)[7]),g,m⟩
  rw [h.shiftTarget,show (copied r)[7] = r[7] by simp [copied]]
  exact cont g

end Kernel.Proofs.Direct.NicBar.LinkChecks
