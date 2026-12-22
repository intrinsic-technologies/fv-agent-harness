import Kernel.Proofs.IngressRunPseudo
import Kernel.Proofs.IngressRunIpLoop
import Kernel.Proofs.IngressRunFoldSites

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p : Addr} {cfg : FilterConfig}
  {id off : Nat} {f : ByteArray}

def firstChecks (cfg : FilterConfig) (f : ByteArray) : Bool :=
  headerOk cfg f && (csumFold (csumAddPairs f 14 10 0) == 0)

structure Seeded (x : View) (cfg : FilterConfig) (f : ByteArray) (y : View) : Prop where
  ip : y.pc = 0x20772a
  mask : low32 y.regs[8] = 0 ↔ firstChecks cfg f = true
  tcp : low32 y.regs[11] = BitVec.ofNat 32 (tcpCount f)
  acc : low32 y.regs[10] = (pseudo f (tcpCount f)).toBitVec
  keep : KeepsRegs [0,1,8,9,10,11] x.regs y.regs
  ram : y.ram = x.ram

theorem Header.after (src : Header D p x) (ram : y.ram = x.ram)
    (keep : KeepsRegs [0,1,8,9,10,11] x.regs y.regs) : Header D p y := by
  refine ⟨?_,?_,(keep 6 (by decide) (by decide)).trans src.data,
    (keep 7 (by decide) (by decide)).trans src.cfg⟩
  · rw [ram]; exact src.frame
  · rw [ram]; exact src.config

def seedPCs := checkPCs ++ (ipSumPCs ++ (ipFoldPCs ++ pseudoPCs))

theorem seedSize : seedPCs.length = 210 := by decide

theorem throughSeed (h : RunService.Payload x.ram id off f)
    (hid : id < 32) (fits : off + f.size ≤ 2048) (lo : 54 ≤ f.size) (hi : f.size ≤ 1514)
    (ins : Installed x.ram cfg) (present : Present x.ram)
    (ip : x.pc = 0x207570) (data : x.regs[6] = ptr id off) (config : x.regs[7] = cfgPtr)
    (len : x.regs[2] = bump f.size) :
    Leaf (RxPost.Buffer id) seedPCs x (Seeded x cfg f) := by
  have src := Header.ofPayload h hid fits lo present data config
  refine (throughHeader h hid fits lo hi ins present ip data config len).bind
    (qs := ipSumPCs ++ (ipFoldPCs ++ pseudoPCs)) fun y a => ?_
  have ha : RunService.Payload y.ram id off f := by rw [a.ram]; exact h
  have k : KeepsRegs [0,1,8,9,10,11] x.regs y.regs := a.keep.mono (by simp)
  refine (ipSum (src.after a.ram k) ha lo a.ip).bind (qs := ipFoldPCs ++ pseudoPCs)
    fun _ b => (ipFold _ b.ip).bind (qs := pseudoPCs) fun z c => ?_
  have ram := c.ram.trans (b.ram.trans a.ram)
  have hc : RunService.Payload z.ram id off f := by rw [ram]; exact h
  have keep := (k.trans (b.keep.mono (by simp))).trans (c.keep.mono (by simp))
  have tcp : low32 z.regs[11] = BitVec.ofNat 32 (tcpCount f) := by
    rw [c.keep 11 (by decide) (by decide),b.keep 11 (by decide) (by decide),a.tcp]
  refine (pseudoHeader (src.after ram keep) hc lo c.ip tcp).weaken fun _ d =>
    ⟨d.ip,?_,?_,d.accEq,keep.trans (d.keep.mono (by simp)),d.ram.trans ram⟩
  · rw [d.keep 8 (by decide) (by decide),c.maskEq,b.acc,b.keep 8 (by decide) (by decide),
      or_zero,a.mask,foldedClear,firstChecks,Bool.and_eq_true,beq_iff_eq]
  · rw [d.keep 11 (by decide) (by decide),tcp]

end Kernel.Proofs.Direct.IngressFilter
