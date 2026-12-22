import Kernel.Proofs.IngressRunTcpLoop

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {cfg : FilterConfig} {f : ByteArray} {id off : Nat}

def tcpSum (f : ByteArray) : UInt32 :=
  (loop f 34 (tcpCount f) (f.size-34) (pseudo f (tcpCount f))).1

theorem tcpSum_eq (lo : 54 ≤ f.size) (hi : f.size ≤ 1514) :
    bitsLoop f (tcpCount f) 34 (f.size-34) (pseudo f (tcpCount f)).toBitVec =
      (tcpSum f).toBitVec := by
  have hn : tcpCount f ≤ 65535 := by
    have := (loadBe16 f 16).toNat_lt
    unfold tcpCount
    omega
  rw [bitsLoop_eq _ hn _ _ _ (by omega),show 34 + tcpCount f - 34 = tcpCount f by omega]
  rfl

theorem finalTest (cfg : FilterConfig) (lo : 54 ≤ f.size) (hi : f.size ≤ 1514) :
    (run cfg f).1 = (firstChecks cfg f && (csumFold (tcpSum f) == 0)) := by
  rw [run,ite_eq_left ⟨lo,hi⟩]
  rfl

def stopIndex (len : Nat) := len - (len-34)%2

def verdictPCs (len : Nat) : List Addr :=
  seedPCs ++ ([0x20772a,0x20772e,0x207734] ++ (tcpLoopPCs (len-34) ++ tcpFoldPCs))

structure Verdict (x : View) (cfg : FilterConfig) (f : ByteArray) (y : View) : Prop where
  ip : y.pc = 0x2077bf
  result : low32 y.regs[8] = 0 ↔ (run cfg f).1 = true
  limit : y.regs[7] = bump (f.size-1)
  cursor : y.regs[11] = bump (stopIndex f.size)
  keep : KeepsRegs [0,1,7,8,9,10,11] x.regs y.regs
  ram : y.ram = x.ram

theorem throughVerdict (h : RunService.Payload x.ram id off f)
    (hid : id < 32) (fits : off + f.size ≤ 2048) (lo : 54 ≤ f.size) (hi : f.size ≤ 1514)
    (ins : Installed x.ram cfg) (present : Present x.ram)
    (ip : x.pc = 0x207570) (data : x.regs[6] = ptr id off) (config : x.regs[7] = cfgPtr)
    (len : x.regs[2] = bump f.size) :
    Leaf (RxPost.Buffer id) (verdictPCs f.size) x (Verdict x cfg f) := by
  refine (throughSeed h hid fits lo hi ins present ip data config len).bind
    (qs := [0x20772a,0x20772e,0x207734] ++ (tcpLoopPCs (f.size-34) ++ tcpFoldPCs))
    fun y a => ?_
  have pay : RunService.Payload y.ram id off f := by rw [a.ram]; exact h
  have src := payload_source pay hid fits
  have d := (a.keep 6 (by decide) (by decide)).trans data
  have l := (a.keep 2 (by decide) (by decide)).trans len
  refine (tcpStart src pay a.ip d l lo hi a.tcp).bind
    (qs := tcpLoopPCs (f.size-34) ++ tcpFoldPCs) fun _ b => ?_
  refine (b.loop (k := f.size-34) (by omega) hi).bind (qs := tcpFoldPCs) fun _ c =>
    (tcpFold _ c.ip).weaken fun _ r => ?_
  refine ⟨r.ip,?_,?_,?_,?_,r.ram.trans (c.ram.trans a.ram)⟩
  · rw [r.maskEq,c.sum,a.acc,tcpSum_eq lo hi,c.keep 8 (by decide) (by decide),
      or_zero,a.mask,foldedClear,finalTest cfg lo hi,Bool.and_eq_true,beq_iff_eq]
  · rw [r.keep 7 (by decide) (by decide),c.limit]
  · rw [r.keep 11 (by decide) (by decide),c.input.cursor]
    rfl
  · exact ((a.keep.mono (by simp)).trans (c.keep.mono (by simp))).trans (r.keep.mono (by simp))

end Kernel.Proofs.Direct.IngressFilter
