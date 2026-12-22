import Kernel.Proofs.FamilyExecPreDataBase
import Kernel.Proofs.FamilyExecPreStrReturn

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.UserCopy.Str (Post Prefix Nonzero byte)

variable {i : Fin 16} {m : Ram} {phase : Bool} {x y : View} {ret : Addr}
  {a e : List (List UInt8)}

theorem stringOfPrefix {j used : Nat}
    (pre : Prefix i 0x123fe60 x (j+1) m)
    (nonzero : Nonzero i x j) (nul : byte i x j = 0)
    (dst : x.regs[6] = BitVec.ofNat 64 used + 0x210b20) :
    ∃ s, s.length = j ∧ StringAt m used s := by
  have out (k : Nat) (hk : k ≤ j) :
      peek m (0x210b20 + BitVec.ofNat 64 (used+k)) = some (byte i x k) := by
    have b := (pre.bytes k (by omega)).2.2
    rw [dst,BitVec.add_comm (BitVec.ofNat 64 used),BitVec.add_assoc] at b
    rw [BitVec.ofNat_add]
    exact b
  let s := (List.range j).map (byte i x)
  have len : s.length = j := by simp [s]
  refine ⟨s,len,?_,?_⟩
  · intro k c hit
    have hk := (List.getElem?_eq_some_iff.mp hit).choose
    rw [len] at hk
    unfold s at hit
    rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range]; exact hk),
      List.getElem_range,Option.map_some] at hit
    have eq := Option.some.inj hit
    subst c
    exact ⟨nonzero k hk,out k (by omega)⟩
  · rw [len,out j (Nat.le_refl _),nul]

theorem Vectors.afterStr (v : Vectors x.ram a e) (post : Post i 0x123fe60 ret x y)
    (dst : x.regs[6] = memLoad x.ram 0x210b18 64 + 0x210b20)
    (room : x.regs[1] = 0x1000 - memLoad x.ram 0x210b18 64) : Vectors y.ram a e := by
  have fits := v.fits
  have small : (a ++ e).length ≤ 32 := by rw [List.length_append]; exact v.small
  have ln : (memLoad x.ram 0x210b18 64).toNat = strOffset (a ++ e) (a ++ e).length := by
    rw [v.len,addr_nat (by omega)]
  have keep := str_keep post dst room (by rw [ln]; exact fits)
  refine ⟨(keep (n := 32) 0x210b10 (.inl ⟨by decide,by decide⟩)).trans v.argc,
    (keep (n := 32) 0x210b14 (.inl ⟨by decide,by decide⟩)).trans v.envc,
    (keep (n := 64) 0x210b18 (.inl ⟨by decide,by decide⟩)).trans v.len,v.small,v.fits,?_⟩
  have d : x.regs[6].toNat = (memLoad x.ram 0x210b18 64).toNat + 0x210b20 := by
    rw [dst,BitVec.toNat_add,ln]
    simp only [BitVec.reduceToNat]
    omega
  have size : x.regs[1].toNat = 0x1000 - (memLoad x.ram 0x210b18 64).toNat := by
    rw [room,BitVec.toNat_sub,ln]
    simp only [BitVec.reduceToNat]
    omega
  refine v.strings.retain small fits (post.frame.mono fun p hp => ?_)
  unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch Window
  simp only [BitVec.reduceSub, BitVec.reduceToNat]
  rcases hp with hp | hp <;> unfold Window at hp <;> omega

def PendingData (phase : Bool) (y : View) : Prop :=
  ∃ a e s, Vectors y.ram a e ∧ (phase = false → e = []) ∧
    StringAt y.ram (strOffset (a ++ e) (a ++ e).length) s ∧
    strOffset (a ++ e) (a ++ e).length + (s.length+1) ≤ 0x1000 ∧
    y.regs[0] = bump s.length

theorem LoopData.str (d : LoopData phase m)
    (ram : x.ram = memStore m 0x123fe98 ret)
    (dst : x.regs[6] = memLoad m 0x210b18 64 + 0x210b20)
    (room : x.regs[1] = 0x1000 - memLoad m 0x210b18 64)
    (post : Post i 0x123fe60 ret x y) (pos : y.regs[0].msb = false) :
    PendingData phase y := by
  have dx : LoopData phase x.ram := by rw [ram]; exact d.ret _
  obtain ⟨a,e,v,mode⟩ := dx
  have len : memLoad x.ram 0x210b18 64 = memLoad m 0x210b18 64 := by
    rw [ram,read_past _ _ _ _ _ (by decide)]
  rw [← len] at dst room
  have vy := v.afterStr post dst room
  obtain ⟨nn,pre,out⟩ := post.result
  generalize hv : y.regs[0] = val at out
  cases out with
  | nul j lt before zb =>
    rw [v.len] at dst room
    obtain ⟨s,sz,str⟩ := stringOfPrefix pre before zb dst
    refine ⟨a,e,s,vy,mode,str,?_,by rw [sz]; exact hv⟩
    have fit := v.fits
    have cap : x.regs[1].toNat = 0x1000 - strOffset (a ++ e) (a ++ e).length := by
      rw [room,BitVec.toNat_sub,addr_nat (by omega)]
      simp only [BitVec.reduceToNat]
      omega
    omega
  | full _ => rw [hv] at pos; exact absurd pos (by decide)
  | miss _ _ _ _ => rw [hv] at pos; exact absurd pos (by decide)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
