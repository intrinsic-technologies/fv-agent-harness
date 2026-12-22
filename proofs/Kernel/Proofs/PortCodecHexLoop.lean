import Kernel.Proofs.PortCodecHexStore
import Kernel.Proofs.PortCodecHexTail

namespace Kernel.Proofs.Direct.Console.Hex
open NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Writer (entry mid exit : Addr) (dec : Bool) (src : Fin 32)
    (scratch : List Nat) (disp : Addr) : Prop where
  write : ∀ {x : View} {k v i : Nat}, x.pc = entry → k < 8 →
    (x.regs[src.val].setWidth 32).toNat = v → x.regs[1] = bump (4*k) →
    x.regs[14]+disp = Tx.atByte i → i < 280 →
    GuardCert 10 x (Written mid scratch i (ascii (nibble v k)) x)
  tail : Tail mid entry exit dec
  save : 1 ∉ scratch ∧ 14 ∉ scratch ∧ 15 ∉ scratch
  srcKeep : src.val ∉ 1::14::15::scratch

variable {entry mid exit disp : Addr} {dec : Bool} {src : Fin 32} {scratch : List Nat}
  {d : BitVec 8} {x y : View} {v k i n : Nat}

theorem WordSites.writer (code : WordSites entry d) (tail : Tail (entry+31) entry exit dec) :
    Writer entry (entry+31) exit dec 0 [2,6,7] (d.signExtend 64) :=
  ⟨code.write,tail,by decide,by decide⟩

theorem MacSites.writer (code : MacSites entry) (tail : Tail (entry+33) entry exit false) :
    Writer entry (entry+33) exit false 6 [7,8,9] 0#64 := by
  refine ⟨?_,tail,by decide,by decide⟩
  intro x k v i ip hk val cx ptr hi
  rw [BitVec.add_zero] at ptr
  exact code.write ip hk val cx ptr hi

def steps (dec : Bool) : Nat := 10+(pointerSteps dec+3)

structure Iteration (entry exit : Addr) (dec : Bool) (scratch : List Nat) (v k i : Nat)
    (x y : View) : Prop where
  ip : y.pc = if k = 0 then exit else entry
  cx : 0 < k → y.regs[1] = bump (4*(k-1))
  ptr : y.regs[14] = x.regs[14]+1
  count : y.regs[15] = if dec then x.regs[15]-1 else x.regs[15]
  keep : KeepsRegs (1::14::15::scratch) x.regs y.regs
  output : Output i [ascii (nibble v k)] x.ram y.ram

theorem Writer.step (w : Writer entry mid exit dec src scratch disp)
    (ip : x.pc = entry) (hk : k < 8) (val : (x.regs[src.val].setWidth 32).toNat = v)
    (cx : x.regs[1] = bump (4*k)) (ptr : x.regs[14]+disp = Tx.atByte i) (hi : i < 280) :
    GuardCert (steps dec) x (Iteration entry exit dec scratch v k i x) := by
  refine (w.write ip hk val cx ptr hi).bind fun y a =>
    (w.tail.run a.pc hk ((a.keep 1 (by decide) w.save.1).trans cx)).weaken fun z b =>
    ⟨b.ip,b.cx,?_,?_,?_,?_⟩
  · rw [b.ptr,a.keep 14 (by decide) w.save.2.1]
  · rw [b.count,a.keep 15 (by decide) w.save.2.2]
  · refine (a.keep.mono (fun _ h => .tail _ (.tail _ (.tail _ h)))).trans (b.keep.mono ?_)
    intro j hj
    simp at hj ⊢
    exact hj.imp_right (fun h => h.imp_right Or.inl)
  · rw [b.ram]
    exact a.output

private theorem ptrNext (ptr : x.regs[14]+disp = Tx.atByte i)
    (step : y.regs[14] = x.regs[14]+1) : y.regs[14]+disp = Tx.atByte (i+1) := by
  rw [step,BitVec.add_assoc,BitVec.add_comm (1 : Addr),← BitVec.add_assoc,ptr]
  unfold Tx.atByte
  rw [BitVec.add_assoc]
  exact congrArg (fun a : Addr => 0x123fd40+a) (bump_next i)

private theorem ptrEnd (a : Addr) (n : Nat) : a+1+bump n = a+bump (n+1) := by
  rw [BitVec.add_assoc,BitVec.add_comm (1 : Addr)]
  exact congrArg (fun b => a+b) (bump_next n)

private theorem countEnd (a : Addr) (n : Nat) : a-1-bump n = a-bump (n+1) := by
  rw [BitVec.sub_sub,BitVec.add_comm (1 : Addr)]
  exact congrArg (fun b => a-b) (bump_next n)

theorem Writer.run (w : Writer entry mid exit dec src scratch disp)
    (ip : x.pc = if n = 0 then exit else entry) (hn : n ≤ 8)
    (val : (x.regs[src.val].setWidth 32).toNat = v)
    (cx : 0 < n → x.regs[1] = bump (4*(n-1)))
    (ptr : x.regs[14]+disp = Tx.atByte i) (fit : i+n ≤ 280) :
    GuardCert (steps dec * n) x
      (Post exit i (hexDigits v n).toUTF8.data.toList (x.regs[14]+bump n)
        (if dec then x.regs[15]-bump n else x.regs[15]) (1::14::15::scratch) x) := by
  induction n generalizing x i with
  | zero =>
    have result := Output.nil (i := i) fit x.ram
    exact .done ⟨ip,by simp [bump],by simp [bump],KeepsRegs.refl _ _,result.frame,result.buffer⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,digits_succ]
    have fst := w.step (k := k) (by simpa using ip) (by omega) val (cx (by omega)) ptr (by omega)
    refine fst.bind fun y a => ?_
    have next : (y.regs[src.val].setWidth 32).toNat = v := by
      rw [a.keep src.val src.isLt w.srcKeep,val]
    refine (ih a.ip (by omega) next a.cx (ptrNext ptr a.ptr) (by omega)).weaken fun z b => ?_
    have rest : Output (i+1) (hexDigits v k).toUTF8.data.toList y.ram z.ram :=
      ⟨b.frame,b.buffer⟩
    have out := a.output.append rest
    refine ⟨b.pc,?_,?_,a.keep.trans b.keep,out.frame,out.buffer⟩
    · rw [b.ptr,a.ptr,ptrEnd]
    · rw [b.count,a.count]
      cases dec
      · rfl
      · exact countEnd _ _

end Kernel.Proofs.Direct.Console.Hex
