import Kernel.Proofs.PortCodecBarLoopSites
import Kernel.Proofs.PrepPciCompare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure BarHead (pc : Addr) (i : Nat) (value : UInt32) (x y : View) : Prop where
  pc : y.pc = pc
  si : y.regs[6] = (barAddr i).toBitVec.setWidth 64
  di : y.regs[7] = 0xcf8
  bx : y.regs[3] = value.toBitVec.setWidth 64
  keep : KeepsRegs [3,6,7] x.regs y.regs
  ram : y.ram = x.ram

structure BarData (pc : Addr) (x y : View) : Prop where
  pc : y.pc = pc
  di : y.regs[7] = 0xcfc
  si : y.regs[6] = x.regs[3]
  keep : KeepsRegs [6,7] x.regs y.regs
  ram : y.ram = x.ram

structure BarTail (head exit : Addr) (i : Nat) (x y : View) : Prop where
  pc : y.pc = if i+1 < 6 then head else exit
  idx : y.regs[14] = bump ((i+1)*4)
  keep : KeepsRegs [14] x.regs y.regs
  ram : y.ram = x.ram

variable {w : InitialWorld} {l : Loader} {x : View} {i : Nat}

private theorem offsetRead {base : Nat} (code : Immutable x.ram) (hi : i < 6)
    (bound : 0x20c520 ≤ base ∧ base ≤ 0x20c560) : PrepCert.Read x.ram (slot base i) 4 := by
  have val : (slot base i).toNat = base + 4*i := addr_nat (by omega)
  have h : Inside inRO (slot base i) 4 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo up
    unfold inRO
    omega
  refine ⟨h.1,⟨by omega,.inr h.2.1⟩,?_,h.apart ?_⟩
  · intro j hj
    rw [code _ (.inr (h.byte j hj))]
    rfl
  · intro p hs hr
    unfold PrepCert.Scratch at hs
    unfold inRO at hr
    omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem headResult (pc : Addr) (v : UInt32)
    (idx : x.regs[14] = bump (i*4)) (hi : i < 6) :
    let r := Vector.set x.regs 3 (v.toBitVec.setWidth 64)
    let r := r.set 6 (((r[14] + (0x80300010#32).signExtend 64).setWidth 32).setWidth 64)
    BarHead pc i v x ⟨pc,r.set 7 0xcf8,x.flags,x.ram⟩ := by
  dsimp only
  refine ⟨rfl,?_,by simp,by simp,?_,rfl⟩
  · have addr : ∀ j : Fin 6,
        (bump (j.val*4) + (0x80300010#32).signExtend 64).setWidth 32 =
          (barAddr j.val).toBitVec := by decide +kernel
    simp (disch := decide) only [Vector.getElem_set_self,Vector.getElem_set_ne,idx]
    rw [addr ⟨i,hi⟩]
  · intro j hj keep
    simp at keep
    simp (disch := omega) only [Vector.getElem_set_ne]

private theorem loadBar {pc : Addr} {d : BitVec 32} {base : Nat} {v : UInt32}
    (load : PrepCert.Site pc (PrepCert.Form.load32X 0x41 3 (.base 14 (.d32 d))))
    (lea : PrepCert.Site (pc+7) (PrepMap.lea32X 0x41 6 (.base 14 (.d32 0x80300010))))
    (mov : PrepCert.Site (pc+7+7) (Form.imm32 0xbf 0xcf8))
    (text : inText (pc+7) ∧ inText (pc+7+7) ∧ inText (pc+7+7+5))
    (bound : 0x20c520 ≤ base ∧ base ≤ 0x20c560)
    (disp : d.signExtend 64 = bump base) (ip : x.pc = pc)
    (idx : x.regs[14] = bump (i*4)) (hi : i < 6) (code : Immutable x.ram)
    (rd : memLoad x.ram (slot base i) 32 = v.toBitVec) :
    PrepCert.Cert w l 3 x (BarHead (pc+7+7+5) i v x) := by
  have ea : x.ea (.base 14 (.d32 d)) 7 = slot base i := by
    change x.regs[14] + d.signExtend 64 = _
    rw [idx,disp,bump_add,show i * 4 + base = base + 4*i by omega]
    rfl
  refine PrepCert.Cert.issue load ip ?_ (fun _ => ?_)
  · change PrepCert.Read x.ram (x.ea (.base 14 (.d32 d)) 7) 4
    rw [ea]; exact offsetRead code hi bound
  · change inText (x.pc+7) ∧ PrepCert.Permit w l .none ∧ PrepCert.Cert w l 2
      ⟨x.pc+7,Vector.set x.regs 3 ((memLoad x.ram (x.ea (.base 14 (.d32 d)) 7) 32).setWidth 64),
       x.flags,x.ram⟩ (BarHead (pc+7+7+5) i v x)
    rw [ip,ea,rd]
    refine ⟨text.1,trivial,?_⟩
    refine PrepCert.Cert.issue lea rfl trivial fun _ => ⟨text.2.1,trivial,?_⟩
    refine PrepCert.Cert.issue mov rfl trivial fun _ => ⟨text.2.2,trivial,.done ?_⟩
    exact headResult _ v idx hi

theorem resetHead (ip : x.pc = 0x20b4ea) (idx : x.regs[14] = bump (i*4))
    (hi : i < 6) (code : Immutable x.ram) :
    PrepCert.Cert w l 3 x (BarHead 0x20b4fd i (resetBars.getD i 0) x) :=
  loadBar (base := 0x20c520) ip20b4ea ip20b4f1 ip20b4f8 (by unfold inText; decide)
    (by decide) rfl ip idx hi code (reset_load code hi)

theorem placeHead (ip : x.pc = 0x20b58e) (idx : x.regs[14] = bump (i*4))
    (hi : i < 6) (code : Immutable x.ram) :
    PrepCert.Cert w l 3 x (BarHead 0x20b5a1 i (placed.getD i 0) x) :=
  loadBar (base := 0x20c560) ip20b58e ip20b595 ip20b59c (by unfold inText; decide)
    (by decide) rfl ip idx hi code (placed_load code hi)

omit [Kernel.Proofs.NetworkConfig] in
private theorem dataResult {v : UInt32} (pc : Addr)
    (bx : x.regs[3] = v.toBitVec.setWidth 64) :
    let r := Vector.set x.regs 7 0xcfc
    BarData pc x ⟨pc,r.set 6 ((r[3].setWidth 32).setWidth 64),x.flags,x.ram⟩ := by
  dsimp only
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp [bx]
  · intro j hj keep
    simp at keep
    simp (disch := omega) only [Vector.getElem_set_ne]

omit [Kernel.Proofs.NetworkConfig] in
private theorem writeBar {pc : Addr} {v : UInt32}
    (mov : PrepCert.Site pc (Form.imm32 0xbf 0xcfc))
    (copy : PrepCert.Site (pc+5) (Form.move32 0xde))
    (text : inText (pc+5) ∧ inText (pc+5+2))
    (ip : x.pc = pc) (bx : x.regs[3] = v.toBitVec.setWidth 64) :
    PrepCert.Cert w l 2 x (BarData (pc+5+2) x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue mov rfl trivial fun _ => ⟨text.1,trivial,?_⟩
  refine PrepCert.Cert.issue copy rfl trivial fun _ => ⟨text.2,trivial,.done ?_⟩
  exact dataResult _ bx

omit [Kernel.Proofs.NetworkConfig] in
theorem resetData (ip : x.pc = 0x20b502)
    (bx : x.regs[3] = (resetBars.getD i 0).toBitVec.setWidth 64) :
    PrepCert.Cert w l 2 x (BarData 0x20b509 x) :=
  writeBar ip20b502 ip20b507 (by unfold inText; decide) ip bx

omit [Kernel.Proofs.NetworkConfig] in
theorem placeData (ip : x.pc = 0x20b5a6)
    (bx : x.regs[3] = (placed.getD i 0).toBitVec.setWidth 64) :
    PrepCert.Cert w l 2 x (BarData 0x20b5ad x) :=
  writeBar ip20b5a6 ip20b5ab (by unfold inText; decide) ip bx

omit [Kernel.Proofs.NetworkConfig] in
private theorem tailResult (head exit : Addr) (idx : x.regs[14] = bump (i*4)) (hi : i < 6)
    (before flags : Addr) :
    let r := Vector.set x.regs 14 (x.regs[14]+4)
    let f := cmpSpec r[14] 24
    BarTail head exit i x
      ⟨if condHolds 5 (StatusFlags.ofRFLAGS (f.store before)) then head else exit,r,flags,x.ram⟩ := by
  dsimp only
  have inc : x.regs[14]+4 = bump ((i+1)*4) := by
    rw [idx,Nat.add_mul,Nat.one_mul]
    exact bump_add _ _
  have back : condHolds 5 (cmpSpec (bump ((i+1)*4)) 24) = decide (i+1 < 6) := by
    have table : ∀ j : Fin 6, condHolds 5 (cmpSpec (bump ((j.val+1)*4)) 24) =
        decide (j.val+1 < 6) := by decide +kernel
    exact table ⟨i,hi⟩
  refine ⟨?_,by simpa only [Vector.getElem_set_self] using inc,?_,rfl⟩
  · simp only [Vector.getElem_set_self,StatusFlags.ofRFLAGS_store,inc,back,decide_eq_true_eq]
  · intro j hj keep
    simp at keep
    simp (disch := omega) only [Vector.getElem_set_ne]

omit [Kernel.Proofs.NetworkConfig] in
private theorem nextBar {pc : Addr}
    (add : PrepCert.Site pc (Form.add8 0x49 0xc6 4))
    (cmp : PrepCert.Site (pc+4) (Form.compare8 0x49 0xfe 0x18))
    (jne : PrepCert.Site (pc+4+4) (Form.jcc 5 0xd2))
    (head exit : Addr) (dest : pc+4+4+2+(0xd2#8).signExtend 64 = head)
    (fall : pc+4+4+2 = exit)
    (text : inText (pc+4) ∧ inText (pc+4+4) ∧ inText head ∧ inText exit)
    (ip : x.pc = pc) (idx : x.regs[14] = bump (i*4)) (hi : i < 6) :
    PrepCert.Cert w l 3 x (BarTail head exit i x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue add rfl trivial fun _ => ⟨text.1,trivial,?_⟩
  refine PrepCert.Cert.issue cmp rfl trivial fun _ => ⟨text.2.1,trivial,?_⟩
  refine PrepCert.Cert.jcc jne head exit dest fall text.2.2.1 text.2.2.2 rfl (.done ?_)
  exact tailResult head exit idx hi _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem resetTail (ip : x.pc = 0x20b50e) (idx : x.regs[14] = bump (i*4)) (hi : i < 6) :
    PrepCert.Cert w l 3 x (BarTail 0x20b4ea 0x20b518 i x) :=
  nextBar ip20b50e ip20b512 ip20b516 0x20b4ea 0x20b518 (by decide +kernel) rfl
    (by unfold inText; decide) ip idx hi

omit [Kernel.Proofs.NetworkConfig] in
theorem placeTail (ip : x.pc = 0x20b5b2) (idx : x.regs[14] = bump (i*4)) (hi : i < 6) :
    PrepCert.Cert w l 3 x (BarTail 0x20b58e 0x20b5bc i x) :=
  nextBar ip20b5b2 ip20b5b6 ip20b5ba 0x20b58e 0x20b5bc (by decide +kernel) rfl
    (by unfold inText; decide) ip idx hi

end Kernel.Proofs.Direct.PortCodec
