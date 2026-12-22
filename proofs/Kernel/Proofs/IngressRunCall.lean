import Kernel.Proofs.IngressRunFinish

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y : View} {cfg : FilterConfig} {f : ByteArray}
  {id off : Nat}

theorem sizeBranch (D : Addr → Prop) (x : View) :
    Leaf D [0x20756a] ⟨0x20756a,x.put 0 (x.regs[2] - 54),
      (cmpSpec (x.regs[2] - 54) 1460).store x.flags,x.ram⟩ (Guarded x) := by
  have dest : (0x20756a : Addr)+6+(0x263 : BitVec 32).signExtend 64 = 0x2077d3 := by
    decide +kernel
  refine .issue SlotModel.IngressFilter.ip20756a rfl ?_ (fun _ => rfl) fun _ =>
    .done ⟨?_,rfl,rfl,rfl⟩
  · change _ → ((0x20756a : Addr)+6+(0x263 : BitVec 32).signExtend 64).toNat < 2^30
    rw [dest]; exact fun _ => by decide
  · change (if condHolds 7 (StatusFlags.ofRFLAGS ((cmpSpec (x.regs[2]-54) 1460).store x.flags))
       then (0x20756a : Addr)+6+(0x263 : BitVec 32).signExtend 64 else 0x207570) = _
    rw [dest,StatusFlags.ofRFLAGS_store,sizeNext_eq]

theorem sizeCompare (D : Addr → Prop) (x : View) :
    Leaf D [0x207564,0x20756a] ⟨0x207564,x.put 0 (x.regs[2] - 54),x.flags,x.ram⟩
      (Guarded x) := by
  refine .issue SlotModel.IngressFilter.ip207564 rfl trivial (fun _ => rfl) fun _ => ?_
  rw [cmpLength]
  have reg : (x.put 0 (x.regs[2] - 54))[0] = x.regs[2] - 54 := by simp [View.put]
  simp only [reg]
  exact sizeBranch D x

def guardPCs : List Addr := [0x207560,0x207564,0x20756a]

theorem sizeGuard (D : Addr → Prop) (ip : x.pc = 0x207560) :
    Leaf D guardPCs x (Guarded x) := by
  refine .issue SlotModel.IngressFilter.ip207560 ip trivial (fun _ => rfl) fun _ => ?_
  rw [leaLength,ip]
  exact sizeCompare D x

def validPCs (len : Nat) : List Addr := guardPCs ++ (verdictPCs len ++ finishPCs)

theorem validSize (len : Nat) :
    (validPCs len).length = 239 + 20*((len-34)/2) + 8*((len-34)%2) := by
  simp only [validPCs,verdictPCs,List.length_append,seedSize,tcpLoopSize,
    show guardPCs.length = 3 by decide,show finishPCs.length = 8 by decide,
    show tcpFoldPCs.length = 11 by decide,List.length_cons,List.length_nil]
  omega

theorem validCall (h : RunService.Payload x.ram id off f)
    (hid : id < 32) (fits : off + f.size ≤ 2048) (lo : 54 ≤ f.size) (hi : f.size ≤ 1514)
    (ins : Installed x.ram cfg) (present : Present x.ram)
    (ip : x.pc = 0x207560) (data : x.regs[6] = ptr id off) (config : x.regs[7] = cfgPtr)
    (len : x.regs[2].toNat = f.size)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Leaf (RxPost.Buffer id) (validPCs f.size) x (Finished cfg f x) := by
  refine (sizeGuard _ ip).bind (qs := verdictPCs f.size ++ finishPCs) fun y g => ?_
  have pc := g.pc
  rw [sizeNext,len,ite_eq_left ⟨lo,hi⟩] at pc
  have d := (g.keep 6 (by decide) (by decide)).trans data
  have c := (g.keep 7 (by decide) (by decide)).trans config
  have l : y.regs[2] = bump f.size := by
    rw [g.keep 2 (by decide) (by decide),← len,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have sp : y.sp = x.sp := g.keep 4 (by decide) (by decide)
  rw [← g.ram] at h ins present
  refine (throughVerdict h hid fits lo hi ins present pc d c l).bind
    (qs := finishPCs) fun _ v => ?_
  exact (v.finish (sp.symm ▸ stack) (by rw [g.ram,sp]; exact ret)).weaken fun _ b => b.before g

end Kernel.Proofs.Direct.IngressFilter
