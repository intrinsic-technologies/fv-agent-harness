import Kernel.Proofs.PortCodecHexMacRead
import Kernel.Proofs.PortCodecHexLoop

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {entry body back exit base : Addr} {d : BitVec 8} {x : View} {j i cost : Nat}
  {mac : MacAddr} {source : Ram → Prop} {adjust : Bool}

structure Indexed (entry exit : Addr) (j : Nat) (x y : View) : Prop where
  ip : y.pc = if j+1 = 6 then exit else entry
  dx : y.regs[2] = bump (j+1)
  keep : KeepsRegs [2] x.regs y.regs
  ram : y.ram = x.ram

private theorem indexResult (entry exit : Addr) (dx : x.regs[2] = bump j) (hj : j < 6)
    (before flags : Addr) :
    let r := Vector.set x.regs 2 (x.regs[2]+1#64)
    let f := cmpSpec r[2] (bump 6)
    Indexed entry exit j x
      ⟨if condHolds 5 (StatusFlags.ofRFLAGS (f.store before)) then entry else exit,r,flags,x.ram⟩ := by
  dsimp only
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self,StatusFlags.ofRFLAGS_store,dx,bump_next]
    exact bump_branch (j+1) hj (by decide) entry exit
  · simp only [Vector.getElem_set_self,dx,bump_next]
  · intro k hk keep
    simp at keep
    simp only [Vector.getElem_set_ne _ _ (Ne.symm keep)]

theorem MacEnd.run (code : MacEnd back entry exit d) (ip : x.pc = back)
    (dx : x.regs[2] = bump j) (hj : j < 6) :
    GuardCert 3 x (Indexed entry exit j x) := by
  apply GuardCert.atPc ip
  hex_issue code.inc
  hex_issue code.cmp
  refine GuardCert.jcc code.jne entry exit code.loop code.done code.low rfl (.done ?_)
  exact indexResult entry exit dx hj _ _

structure MacCode (entry body back exit base : Addr) (cost : Nat) (adjust : Bool)
    (mac : MacAddr) (source : Ram → Prop) : Prop where
  prepare : ∀ {x : View} {j : Nat}, x.pc = entry → x.regs[0] = base →
    x.regs[2] = bump j → j < 6 → source x.ram →
    GuardCert cost x (Prepared body (baByte mac.toBytes j)
      (if adjust then base-x.regs[14] else x.regs[15]) x)
  writer : Writer body (body+33) back false 6 [7,8,9] 0#64
  finish : ∃ d, MacEnd back entry exit d
  stable : ∀ {m r : Ram} {i : Nat} {bs : List UInt8}, source m → Output i bs m r → source r

structure MacStep (entry exit : Addr) (j i : Nat) (b : UInt8) (count : Addr)
    (x y : View) : Prop where
  ip : y.pc = if j+1 = 6 then exit else entry
  dx : y.regs[2] = bump (j+1)
  ptr : y.regs[14] = Tx.atByte (i+2)
  count : y.regs[15] = count
  keep : KeepsRegs [1,2,6,7,8,9,14,15] x.regs y.regs
  output : Output i (hexDigits b.toNat 2).toUTF8.data.toList x.ram y.ram

theorem MacCode.step (code : MacCode entry body back exit base cost adjust mac source)
    (ip : x.pc = entry) (ax : x.regs[0] = base) (dx : x.regs[2] = bump j)
    (hj : j < 6) (src : source x.ram) (ptr : x.regs[14] = Tx.atByte i) (fit : i+2 ≤ 280) :
    GuardCert (cost+31) x (MacStep entry exit j i (baByte mac.toBytes j)
      (if adjust then base-Tx.atByte i else x.regs[15]) x) := by
  obtain ⟨_,ending⟩ := code.finish
  refine (code.prepare ip ax dx hj src).bind (m := 31) fun y a => ?_
  have py := (a.keep 14 (by decide) (by decide)).trans ptr
  have write := code.writer.run (x := y) (n := 2) (i := i) a.ip (by decide) a.value
    (fun _ => a.cx) (by rw [BitVec.add_zero,py]) fit
  refine write.bind (m := 3) fun z b => ?_
  have dz := (b.keep 2 (by decide) (by decide)).trans
    ((a.keep 2 (by decide) (by decide)).trans dx)
  refine (ending.run b.pc dz hj).weaken fun t c => ⟨c.ip,c.dx,?_,?_,?_,?_⟩
  · rw [c.keep 14 (by decide) (by decide),b.ptr,py]
    unfold Tx.atByte
    rw [BitVec.add_assoc,bump_add]
  · rw [c.keep 15 (by decide) (by decide)]
    have eq : z.regs[15] = y.regs[15] := b.count
    rw [eq,a.count,ptr]
  · exact (a.keep.mono (by decide)).trans
      ((b.keep.mono (by decide)).trans (c.keep.mono (by decide)))
  · rw [c.ram,← a.ram]
    exact ⟨b.frame,b.buffer⟩

end Kernel.Proofs.Direct.Console.Hex
