import Kernel.Proofs.PortCodecParsePair

namespace Kernel.Proofs.Direct.PrepParams.HexLoop
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {a : Addr}
variable {i : Nat} {x y : View}

structure Head (e : PlatformEnv) (a : Addr) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if i = 32 then 0x20b095 else 0x20b010
  cursor : Cursor e a x i y

private def advanced (r : Regs) (cl : Addr) : Regs :=
  let r := r.set 2 (r[0]+1)
  let r := r.set 1 cl
  let r := r.set 14 (r[14]+2)
  r.set 0 r[2]

private theorem advanceResult (s : Cursor e a x i y) (hi : i < 32)
    (decoded : y.regs[2].setWidth 8 = (baByte e.bootSeed i).toBitVec)
    (cl before flags : Addr) :
    let r := advanced y.regs cl
    let f := cmpSpec r[2] 32
    Head e a x (i+1) ⟨if condHolds 5 (StatusFlags.ofRFLAGS (f.store before))
        then 0x20b010 else 0x20b095,r,flags,
      memStore y.ram (0x123fef8#64 + bump i) (y.regs[2].setWidth 8)⟩ := by
  dsimp only
  simp (disch := decide) only [advanced,Vector.getElem_set_ne,Vector.getElem_set_self,
    s.idx,StatusFlags.ofRFLAGS_store]
  refine ⟨?_,s.next hi decoded cl flags _⟩
  change (if condHolds 5 (cmpSpec (bump i + 1) 32) then (0x20b010 : Addr) else 0x20b095) = _
  rw [show bump i + 1 = bump (i+1) from bump_next _]
  exact bump_branch (limit := 32) (i+1) hi (by decide) _ _

private theorem afterStore (s : Cursor e a x i y) (hi : i < 32)
    (decoded : y.regs[2].setWidth 8 = (baByte e.bootSeed i).toBitVec)
    (flags : Addr) :
    PrepCert.Cert w l 7 ⟨0x20b079,y.regs,flags,
      memStore y.ram (0x123fef8#64 + bump i) (y.regs[2].setWidth 8)⟩ (Head e a x (i+1)) := by
  hex_step ip20b079 to 0x20b07d
  hex_step ip20b07d to 0x20b081
  hex_step ip20b081 to 0x20b084
  hex_step ip20b084 to 0x20b088
  hex_step ip20b088 to 0x20b08b
  hex_step ip20b08b to 0x20b08f
  refine PrepCert.Cert.jccNear ip20b08f 0x20b010 0x20b095 (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
  exact advanceResult s hi decoded _ _ _

private theorem store (s : Cursor e a x i y) (h : HexInput e a x) (hi : i < 32)
    (decoded : y.regs[2].setWidth 8 = (baByte e.bootSeed i).toBitVec)
    (flags : Addr) :
    PrepCert.Cert w l 8 ⟨0x20b076,y.regs,flags,y.ram⟩ (Head e a x (i+1)) := by
  have ea : y.ea (.sib 3 (some 0) 0 .none) 3 = 0x123fef8#64 + bump i := by
    change y.regs[3] + (y.regs[0] <<< 0) + 0 = _
    rw [s.dst,s.idx]
    simp
  obtain ⟨guard,permit⟩ := s.guard (w := w) (l := l) h hi (y.regs[2].setWidth 8)
  refine PrepCert.Cert.issue ip20b076 rfl ?_ (fun _ => ⟨?_,?_⟩)
  · change PrepCert.Store y.ram (y.ea (.sib 3 (some 0) 0 .none) 3) 1
    rw [ea]; exact guard
  · change inText 0x20b079
    unfold inText
    decide
  · change PrepCert.Permit w l (.store (y.ea (.sib 3 (some 0) 0 .none) 3) (y.regs[2].setWidth 8)) ∧
      PrepCert.Cert w l 7 ⟨0x20b079,y.regs,flags,
        memStore y.ram (y.ea (.sib 3 (some 0) 0 .none) 3) (y.regs[2].setWidth 8)⟩ _
    rw [ea]
    exact ⟨permit,afterStore s hi decoded flags⟩

private theorem passTest (s : Cursor e a x i y) (h : HexInput e a x) (hi : i < 32)
    (decoded : y.regs[2].setWidth 8 = (baByte e.bootSeed i).toBitVec)
    (di : y.regs[7].setWidth 8 = 1) (af : Bool) (flags : Addr) :
    let f := testSpec af (y.regs[7].setWidth 8) 1
    PrepCert.Cert w l 8 ⟨if condHolds 4 (StatusFlags.ofRFLAGS (f.store y.flags))
      then 0x20b09b else 0x20b076,y.regs,flags,y.ram⟩ (Head e a x (i+1)) := by
  dsimp only
  rw [StatusFlags.ofRFLAGS_store,di,test_je]
  exact store s h hi decoded flags

theorem finishByte (s : Cursor e a x i y) (h : HexInput e a x) (hi : i < 32)
    (ip : y.pc = 0x20b070) (decoded : y.regs[2].setWidth 8 = (baByte e.bootSeed i).toBitVec)
    (di : y.regs[7].setWidth 8 = 1) : PrepCert.Cert w l 10 y (Head e a x (i+1)) := by
  apply PrepCert.Cert.atPc ip
  hex_step ip20b070 to 0x20b074
  refine PrepCert.Cert.jcc ip20b074 0x20b09b 0x20b076 (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  exact passTest s h hi decoded di _ _

theorem parseByte (h : HexInput e a x) (hi : i < 32) (s : Head e a x i y) :
    PrepCert.Cert w l (pairCost (baByte e.bootSeed i) + 10) y (Head e a x (i+1)) := by
  have ip : y.pc = 0x20b010 := s.pc.trans (ite_eq_right (Nat.ne_of_lt hi))
  exact (parsePair ip (s.cursor.digits h hi)).bind (k := 10) fun _ d =>
    finishByte (s.cursor.preserve d.same) h hi d.pc d.dx d.di

end Kernel.Proofs.Direct.PrepParams.HexLoop
