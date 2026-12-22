import Kernel.Proofs.PrepPciScanCert
import Kernel.Proofs.PrepPciSiblingRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {l : Loader} {x : View} {v : UInt32} {i : Nat}
variable {g : Setup} {a : UInt32} {m : Ram}

namespace Sibling

structure Advanced (i : Nat) (v : UInt32) (x y : View) : Prop where
  ram : y.ram = x.ram
  sp : y.sp = 0x123fec0
  idx : y.regs[14] = bump i
  out : (Index (i+1) y ∧ v.toBitVec.extractLsb' 0 16 = 0xffff) ∨
    (y.pc = 0x20b3e8 ∧ v.toBitVec.extractLsb' 0 16 ≠ 0xffff)

omit [Kernel.Proofs.NetworkConfig] in
theorem advance (ip : x.pc = 0x20b3db) (sp : x.sp = 0x123fec0)
    (ax : x.regs[0] = v.toBitVec.setWidth 64) (idx : x.regs[14] = bump i)
    (bx : x.regs[3] = bump (endpoint+(i+1)*8)) (hi : i < 31) :
    PrepCert.Cert w l 4 x (Advanced i v x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b3db rfl trivial fun _ => ⟨by change inText 0x20b3de; unfold inText; decide,trivial,?_⟩
  let f := (addSpec (x.regs[3].setWidth 32) 8).2.store x.flags
  change PrepCert.Cert w l 3 ⟨0x20b3de, Vector.set x.regs 3
    ((x.regs[3].setWidth 32 + 8).setWidth 64),f,x.ram⟩ _
  rw [bx,stride (by omega)]
  let rs := Vector.set x.regs 3 (bump (endpoint+(i+1+1)*8))
  have r14 : rs[14] = bump i := by simp [rs,idx]
  refine PrepCert.Cert.issue ip20b3de rfl trivial fun _ => ⟨by change inText 0x20b3e2; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 2 ⟨0x20b3e2,Vector.set rs 1 (((rs[14]+1#64).setWidth 32).setWidth 64),f,x.ram⟩ _
  rw [r14,bump_next,narrow (by omega)]
  let r := Vector.set rs 1 (bump (i+1))
  have eax : r[0] = v.toBitVec.setWidth 64 := by simp [r,rs,ax]
  have stack : r[4] = 0x123fec0 := by simpa [r,rs] using (show x.regs[4] = _ from sp)
  refine PrepCert.Cert.issue ip20b3e2 rfl trivial fun _ => ⟨by change inText 0x20b3e6; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b3e6,r,(cmpSpec (r[0].setWidth 16) ((0xff#8).signExtend 16)).store f,x.ram⟩ _
  rw [eax]
  refine PrepCert.Cert.jcc ip20b3e6 0x20b3ca 0x20b3e8 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨rfl,stack,?_,?_⟩)
  · change r[14] = _
    simp [r,r14]
  · simp only [StatusFlags.ofRFLAGS_store,sibling_branch]
    by_cases absent : v.toBitVec.extractLsb' 0 16 = 0xffff
    · rw [ite_eq_left absent]
      refine .inl ⟨⟨rfl,stack,?_,?_⟩,absent⟩
      · change r[3] = _
        simp [r,rs]
      · change r[1] = _
        simp [r]
    · rw [ite_eq_right absent]
      exact .inr ⟨rfl,absent⟩

theorem leave (ip : x.pc = 0x20b3e8) (sp : x.sp = 0x123fec0) (idx : x.regs[14] = bump i)
    (hi : i ≤ 31) (kept : Kept 0x123fec0 m x.ram) (ok : i = 31 ↔ Scan g.h 32) :
    Block g x (query a) (Survey m 0x20b3f4 (Scan g.h 32)) := by
  refine Block.cert (finish ip idx hi sp) ?_
  rintro y ⟨ram,stack,bx,pc⟩
  refine Block.done ⟨stack,bx,by rw [ram]; exact kept,⟨a,rfl⟩,?_⟩
  split at pc
  · exact .inr ⟨pc,fun h => by have := ok.mpr h; omega⟩
  · exact .inl ⟨pc,ok.mp (by omega)⟩

theorem loop (left : Nat) (eq : i + left = 31) (state : Index i x)
    (kept : Kept 0x123fec0 m x.ram) (before : Scan g.h (i+1)) :
    Block g x (query a) (Survey m 0x20b3f4 (Scan g.h 32)) := by
  induction left generalizing i x a with
  | zero =>
    have isLast : i = 31 := by omega
    subst i
    refine Block.cert (head state (by decide)) ?_
    intro y out
    exact leave (by simpa using out.ip) out.sp out.idx (by decide)
      (by rw [out.ram]; exact kept) ⟨fun _ => before,fun _ => rfl⟩
  | succ n ih =>
    have hi : i < 31 := by omega
    refine Block.cert (head state (Nat.le_of_lt hi)) ?_
    intro y out
    have ip : y.pc = 0x20b3d2 := by rw [out.ip,ite_eq_right (by omega)]
    have k : Kept 0x123fec0 m y.ram := by rw [out.ram]; exact kept
    refine Block.bind (next_sibling (g := g) (a := a) (j := i+1) ip out.sp out.bx
      (by omega) (by omega) k.back) ?_
    rintro z p ⟨io,rfl⟩
    have idx := (io.keep 14 (by decide) (by decide)).trans out.idx
    have bx := (io.keep 3 (by decide) (by decide)).trans out.bx
    refine Block.cert (advance io.ip io.sp io.eax idx bx hi) ?_
    intro t post
    have frame : Kept 0x123fec0 m t.ram := by rw [post.ram]; exact k.trans io.kept
    rcases post.out with ⟨next,absent⟩ | ⟨stop,found⟩
    · exact ih (by omega) next frame ((scan_step (by omega)).mpr ⟨before,absent⟩)
    · refine leave stop post.sp post.idx (Nat.le_of_lt hi) frame ⟨fun _ => by omega,?_⟩
      exact fun all => (found (all (i+1) (by omega) (by omega))).elim

theorem walk (g : Setup) : Walk g 0x20b3a8 0x20b3f4 (Scan g.h 32) := by
  intro x a ip sp _ back
  refine Block.cert (clear_bx ip20b3a8 ip (by unfold inText; decide)) ?_
  rintro y ⟨pc,regs,mem⟩
  have st : y.sp = 0x123fec0 := by
    change y.regs[4] = _
    simpa [regs] using (show x.regs[4] = _ from sp)
  refine Block.bind (first_sibling (a := a) (g := g) pc st (by rw [mem]; exact back)) ?_
  rintro z p ⟨io,rfl⟩
  refine Block.cert (first io.ip io.eax) ?_
  rintro t ⟨ram,same,out⟩
  have st' : t.sp = 0x123fec0 := by
    change t.regs[4] = _
    rw [same]; exact io.sp
  have frame : Kept 0x123fec0 x.ram t.ram := by rw [ram,← mem]; exact io.kept
  rcases out with ⟨pass,absent⟩ | ⟨fail,found⟩
  · refine Block.cert (start pass st') ?_
    rintro u ⟨state,mem'⟩
    refine loop 30 rfl state (by rw [mem']; exact frame) ?_
    intro j lo hi
    have : j = 1 := by omega
    subst j
    exact absent
  · refine Block.done ⟨st',?_,frame,⟨_,rfl⟩,.inr ⟨fail,fun all => found (all 1 (by decide) (by decide))⟩⟩
    rw [same,io.keep 3 (by decide) (by decide),regs]
    simp

end Sibling

theorem enumerate (ip : x.pc = 0x20b10b) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {} (Survey x.ram 0x20b3f4 (Tests g.h ∧ Scan g.h 32)) :=
  Block.bind (topology ip sp back) fun out => out.append (Sibling.walk g)

end Kernel.Proofs.Direct.PrepPci
