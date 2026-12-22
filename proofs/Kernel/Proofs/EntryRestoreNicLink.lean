import Kernel.Proofs.EntryRestoreNicSites
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.Relative

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Link
open X86 X86.Helpers X86.Machine X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Sites (p reject payload other : Addr) : Prop where
  rangeCmp : Site p (cmp16ImmX 0x41 0xf9 4)
  above : Site (p+5) (Form.jcc 7 0xd7)
  rangeTarget : p+5+2+(0xd7#8).signExtend 64 = reject
  copy : Site (p+7) (ProcRecovery.movzx16X 0x45 0xc1)
  clear : Site (p+7+4) (Form.xor32 0xf6)
  bit : Site (p+7+4+2) (bt32X 0x45 0xc5)
  absent : Site (p+7+4+2+4) (Form.jcc 3 0xcb)
  bitTarget : p+7+4+2+4+2+(0xcb#8).signExtend 64 = reject
  oneCmp : Site (p+19) (cmp16ImmX 0x41 0xf9 1)
  equal : Site (p+19+5) (Form.jcc 4 0xc4)
  oneTarget : p+19+5+2+(0xc4#8).signExtend 64 = reject
  zeroTest : Site (p+26) (PrepMap.test32X 0x45 0xc0)
  nonzero : Site (p+26+3) (Form.jcc 5 0x0e)
  otherTarget : p+26+3+2+(0x0e#8).signExtend 64 = other
  scale : Site (p+31) (PrepPci.shl32 0xe7 6)
  shiftTarget : p+31+3 = payload
  rejectLow : reject.toNat < 2^30
  otherLow : other.toNat < 2^30

theorem first : Sites 0x209234 0x209212 0x209256 0x209261 :=
  ⟨ip209234,ip209239,by decide,ip20923b,ip20923f,ip209241,ip209245,by decide,
    ip209247,ip20924c,by decide,ip20924e,ip209251,by decide,ip209253,
    by decide,by decide,by decide⟩

theorem second : Sites 0x20937c 0x20935a 0x20939e 0x2093a9 :=
  ⟨ip20937c,ip209381,by decide,ip209383,ip209387,ip209389,ip20938d,by decide,
    ip20938f,ip209394,by decide,ip209396,ip209399,by decide,ip20939b,
    by decide,by decide,by decide⟩

variable {p reject payload other : Addr} {n : Nat} {Q : View → Prop}
  {r : Regs} {f : Addr} {m : Ram}

def enabled (mask g : Addr) :=
  (mask.setWidth 32).getLsbD (bitOffset (g.setWidth 32))

def copied (r : Regs) := Vector.set (Vector.set r 8 r[9]) 6 0

theorem Sites.range (h : Sites p reject payload other) (small : r[9].toNat < 65536)
    (cont : ∀ f', Cert n ⟨if 4 < r[9].toNat then reject else p+7,r,f',m⟩ Q) :
    Cert (n+2) ⟨p,r,f,m⟩ Q := by
  refine .issue h.rangeCmp rfl trivial fun _ => ?_
  change Cert (n+1) ⟨p+5,r,(cmpSpec (r[9].setWidth 16) 4).store f,m⟩ _
  refine Cert.jcc h.above reject (p+7) h.rangeTarget (by rw [BitVec.add_assoc]; rfl)
    h.rejectLow rfl ?_
  have val : (r[9].setWidth 16).toNat = r[9].toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,val,decide_eq_true_eq]
  exact cont _

theorem Sites.mask (h : Sites p reject payload other) (small : r[9].toNat < 5)
    (cont : ∀ f', Cert n ⟨if enabled r[13] r[9] then p+19 else reject,copied r,f',m⟩ Q) :
    Cert (n+4) ⟨p+7,r,f,m⟩ Q := by
  refine .issue h.copy rfl trivial fun _ => ?_
  change Cert (n+3) ⟨p+7+4,Vector.set r 8 (((r[9].setWidth 16).setWidth 32).setWidth 64),f,m⟩ _
  have val : ((r[9].setWidth 16).setWidth 32).setWidth 64 = r[9] := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  rw [val]
  refine .issue h.clear rfl trivial fun q => ?_
  let old := ((Vector.set r 8 r[9])[6]).setWidth 32
  let ff := (xorSpec (oracleBit q.oracle) old old).2.store f
  change Cert (n+2) ⟨p+7+4+2,Vector.set (Vector.set r 8 r[9]) 6
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),ff,m⟩ _
  rw [Form.xor_self]
  change Cert (n+2) ⟨p+7+4+2,copied r,ff,m⟩ _
  refine .issue h.bit rfl trivial fun t => ?_
  let u := fun i => oracleBit (oracleSkip t.oracle i)
  change Cert (n+1) ⟨p+7+4+2+4,copied r,(btSpec u (StatusFlags.ofRFLAGS ff)
    ((copied r)[13].setWidth 32) ((copied r)[8].setWidth 32)).store ff,m⟩ _
  refine Cert.jcc h.absent reject (p+19) h.bitTarget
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

theorem Sites.one (h : Sites p reject payload other) (small : r[9].toNat < 5)
    (cont : ∀ f', Cert n ⟨if r[9] = 1 then reject else p+26,copied r,f',m⟩ Q) :
    Cert (n+2) ⟨p+19,copied r,f,m⟩ Q := by
  refine .issue h.oneCmp rfl trivial fun _ => ?_
  change Cert (n+1) ⟨p+19+5,copied r,(cmpSpec ((copied r)[9].setWidth 16) 1).store f,m⟩ _
  refine Cert.jcc h.equal reject (p+26) h.oneTarget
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

theorem Sites.zero (h : Sites p reject payload other) (small : r[9].toNat < 5)
    (cont : ∀ f', Cert n ⟨if r[9] = 0 then p+31 else other,copied r,f',m⟩ Q) :
    Cert (n+2) ⟨p+26,copied r,f,m⟩ Q := by
  refine .issue h.zeroTest rfl trivial fun q => ?_
  let v := (copied r)[8].setWidth 32
  let af := oracleBit q.oracle
  change Cert (n+1) ⟨p+26+3,copied r,(testSpec af v v).store f,m⟩ _
  refine Cert.jcc h.nonzero other (p+31) h.otherTarget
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

def scaled (d : Addr) := ((d.setWidth 32) <<< 6).setWidth 64

theorem scaled_nat (d : Addr) (small : d.toNat < 16) : (scaled d).toNat = 64*d.toNat := by
  simp only [scaled,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem Sites.shift (h : Sites p reject payload other)
    (cont : ∀ f', Q ⟨payload,Vector.set (copied r) 7 (scaled r[7]),f',m⟩) :
    Cert 1 ⟨p+31,copied r,f,m⟩ Q := by
  refine .issue h.scale rfl trivial fun q => .done ?_
  let g := ((PrepPci.shl32 0xe7 6).eval ⟨p+31,copied r,f,m⟩ q).flags
  change Q ⟨p+31+3,Vector.set (copied r) 7 (scaled (copied r)[7]),g,m⟩
  rw [h.shiftTarget,show (copied r)[7] = r[7] by simp [copied]]
  exact cont g

end Kernel.Proofs.Direct.EntryRestore.Nic.Link
