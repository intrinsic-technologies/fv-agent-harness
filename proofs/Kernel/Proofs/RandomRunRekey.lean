import Kernel.Proofs.RandomRunRekeySites
import Kernel.Proofs.RngStack
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def fresh (m : Ram) (s : Addr) : Rng.Seed :=
  fun i => (peek m (s + bump i)).getD 0

def keyPc (i : Nat) : Addr := if i = 8 then 0x206cb4 else 0x206ca0

structure KeyLoop (x : View) (s : Addr) (i : Nat) (y : View) : Prop where
  pc : y.pc = keyPc i
  index : y.regs[0] = Rng.offset i
  bp : y.regs[5] = s + 112
  regs : KeepsRegs [0,1] x.regs y.regs
  data : Rng.copied (fresh x.ram s) i y.ram
  frame : Frame (Rng.Outside i) x.ram y.ram

structure Rekeyed (x : View) (s : Addr) (y : View) : Prop where
  pc : y.pc = 0x206cbf
  regs : KeepsRegs [0,1] x.regs y.regs
  data : Rng.copied (fresh x.ram s) 8 y.ram
  counter : WordAt y.ram 0x629960 0
  frame : Frame Rng.OutsideState x.ram y.ram

variable {x y : View} {s : Addr} {i : Nat}

theorem keyAddress (s j : Addr) : s + 112 + j + 0xffffffffffffff90#64 = s + j := by
  rw [BitVec.add_assoc s 112 j,BitVec.add_comm 112 j,← BitVec.add_assoc,BitVec.add_assoc]
  change s + j + 0 = s + j
  exact BitVec.add_zero _

theorem keyPc_eq (hi : i ≤ 8) :
    (if condHolds 5#4 (cmpSpec (Rng.offset i) 32#64) then 0x206ca0#64 else 0x206cb4) =
      keyPc i := by
  change (if condHolds 5 (cmpSpec (Rng.offset i) 32#64) then 0x206ca0#64 else 0x206cb4) = _
  rw [neq_branch]
  have eq : Rng.offset i = 32#64 ↔ i = 8 := by
    rw [Rng.offset,addr_eq,addr_nat (by omega)]
    change 4*i = 32 ↔ _
    omega
  by_cases he : i = 8
  · simp [keyPc,he,Rng.offset]
  · simp [keyPc,he,mt eq.mp he]

theorem keyGrow (h : KeyLoop x s i y) (hi : i < 8)
    (read : Inside (Rng.Outside i) (s + Rng.offset i) 4) :
    let word := memLoad y.ram (s + Rng.offset i) 32
    let out := memStore y.ram (Rng.dst i) word
    Rng.copied (fresh x.ram s) (i+1) out ∧ Frame (Rng.Outside (i+1)) x.ram out := by
  have keep : Frame (fun p => ¬ Window (0x629940 + 4*i) 4 p) y.ram
      (memStore y.ram (Rng.dst i) (memLoad y.ram (s + Rng.offset i) 32)) :=
    away _ _ _ (by omega) fun _ w nw => nw w
  constructor
  · unfold Rng.copied
    rw [Nat.mul_succ]
    apply Bytes.append
    · exact h.data.frame keep (by omega) (by intro p hp; unfold Window at *; omega)
    · intro j hj
      rw [BitVec.ofNat_add]
      refine Eq.trans (memStore_getElem?_self_of_le y.ram (Rng.dst i)
        (memLoad y.ram (s + Rng.offset i) 32) (by decide) j hj) ?_
      rw [h.frame.load read,storedByte_memLoad _ _ j hj]
      unfold fresh Rng.offset bump
      rw [BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  · refine (h.frame.mono ?_).trans (keep.mono ?_) <;>
      intro p hp <;> unfold Rng.Outside Window at * <;> omega

theorem keyCycle (stack : Inside Workspace s 64) (sep : 0x629968 ≤ s.toNat)
    (hi : i < 8) (h : KeyLoop x s i y) : Cert 5 y (KeyLoop x s (i+1)) := by
  have pc : y.pc = 0x206ca0 := h.pc.trans (by simp [keyPc,Nat.ne_of_lt hi])
  have src : Inside Workspace (s + Rng.offset i) 4 := stack.sub _ _ (by omega)
  have fetch : Inside Inputs (s + Rng.offset i) 4 := src.mono fun _ g => .inl g
  have num : (s + Rng.offset i).toNat = s.toNat + 4*i := addr_sum _ _ (by have := stack.1; omega)
  have read : Inside (Rng.Outside i) (s + Rng.offset i) 4 := by
    refine ⟨src.1,src.2.1,?_⟩
    intro p lo _
    unfold Rng.Outside Window
    omega
  have target : Rng.offset i + 0x629940#64 = Rng.dst i := by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add 0x629940 (4*i)).symm
  have dest : Inside Workspace (Rng.dst i) 4 := by
    unfold Inside Rng.dst
    rw [addr_nat (by omega)]
    exact ⟨by omega, by omega, fun _ lo up => .inl ⟨by omega,by omega⟩⟩
  apply Cert.atPc pc
  direct_step ip206ca0
  · rw [h.bp,h.index,keyAddress]; exact fetch
  direct_step ip206ca4
  · rw [h.index,target]; exact dest
  direct_step ip206caa
  direct_step ip206cae
  direct_jcc ip206cb2 to 0x206ca0 else 0x206cb4
  apply Cert.done
  rw [h.index,h.bp,keyAddress,target,Rng.incr]
  have grow := keyGrow h hi read
  refine ⟨keyPc_eq (i := i+1) (by omega),?_,?_,?_,grow.1,grow.2⟩
  · simp
  · simp [h.bp]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
    exact h.regs j hj (by simpa using keep)

theorem keyStart (pc : x.pc = 0x206c96) (bp : x.regs[5] = s + 112) :
    Cert 2 x (KeyLoop x s 0) := by
  apply Cert.atPc pc
  random_key_start []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,fun _ hi => by omega,Frame.refl _⟩
  · simp [Form.xor_self,Rng.offset]
  · simp [bp]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1]

theorem keyReset (h : KeyLoop x s 8 y) : Cert 1 y (Rekeyed x s) := by
  have pc : y.pc = 0x206cb4 := h.pc
  apply Cert.atPc pc
  random_key_reset []
  apply Cert.done
  refine ⟨rfl,h.regs,?_,WordAt.write _ _ _,?_⟩
  · apply Bytes.frame h.data (Rng.reset_frame _) (by decide)
    intro p hp
    unfold Window at *
    omega
  · refine (h.frame.mono ?_).trans ((Rng.reset_frame _).mono ?_)
    · intro p hp; unfold Rng.OutsideState Rng.Outside Window at *; omega
    · intro p hp; unfold Rng.OutsideState Window at *; omega

theorem rekey (pc : x.pc = 0x206c96) (bp : x.regs[5] = s + 112)
    (stack : Inside Workspace s 64) (sep : 0x629968 ≤ s.toNat) :
    Cert 43 x (Rekeyed x s) := by
  refine (keyStart pc bp).bind (m := 41) fun y hy => ?_
  exact (Cert.iterate (cost := 5) (limit := 8) (KeyLoop x s)
    (fun hi h => keyCycle stack sep hi h) 8 rfl hy).bind fun _ h => keyReset h

end Kernel.Proofs.Direct.RandomRun
