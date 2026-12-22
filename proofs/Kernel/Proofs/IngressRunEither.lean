import Kernel.Proofs.IngressRunCall

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {cfg : FilterConfig} {f : ByteArray} {id off : Nat}

theorem shortLeaf (D : Addr → Prop) (ip : x.pc = 0x2077d3)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Leaf D [0x2077d3,0x2077d5] x (Rejected x) := by
  apply Leaf.atPc ip
  refine .issue SlotModel.IngressFilter.ip2077d3 rfl trivial (fun _ => rfl) fun _ =>
    .issue SlotModel.IngressFilter.ip2077d5 rfl ?_ (fun _ => rfl) fun _ =>
    .done ⟨?_,?_,?_,?_,rfl⟩
  · have g : Inside Inputs x.sp 8 ∧ (memLoad x.ram x.sp 64).toNat < 2^30 :=
      ⟨stack,by rw [ret]; decide⟩
    simp only [Form.ret]
    direct_regs [Form.xor32]
    exact g
  · direct_regs [Form.ret,Form.xor32]
    exact ret
  · direct_regs [Form.ret,Form.xor32]
  · direct_regs [Form.ret,Form.xor32]
  · intro j hj ne
    simp at ne
    direct_regs [Form.ret,Form.xor32,Ne.symm ne.1,Ne.symm ne.2]

def shortPCs := guardPCs ++ [0x2077d3,0x2077d5]

theorem rejectLeaf (D : Addr → Prop) (ip : x.pc = 0x207560)
    (bad : ¬ (54 ≤ x.regs[2].toNat ∧ x.regs[2].toNat ≤ 1514))
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Leaf D shortPCs x (Rejected x) := by
  refine (sizeGuard D ip).bind (qs := [0x2077d3,0x2077d5]) fun y g => ?_
  have pc := g.pc
  rw [sizeNext,ite_eq_right bad] at pc
  have sp : y.sp = x.sp := g.keep 4 (by decide) (by decide)
  refine (shortLeaf D pc (sp.symm ▸ stack) (by rw [g.ram,sp]; exact ret)).weaken fun z h => ?_
  exact ⟨h.pc,h.result,h.sp.trans (by rw [sp]),
    (g.keep.mono (by simp)).trans h.keep,h.ram.trans g.ram⟩

def callPCs (len : Nat) : List Addr :=
  if 54 ≤ len ∧ len ≤ 1514 then validPCs len else shortPCs

def callCost (len : Nat) : Nat :=
  if 54 ≤ len ∧ len ≤ 1514 then 239 + 20*((len-34)/2) + 8*((len-34)%2) else 5

theorem callSize (len : Nat) : (callPCs len).length = callCost len := by
  unfold callPCs callCost
  split
  · exact validSize len
  · rfl

structure Exit (cfg : FilterConfig) (f : ByteArray) (x y : View) : Prop
    extends Returned cfg f x y where
  checked : 54 ≤ f.size ∧ f.size ≤ 1514 → Finished cfg f x y
  short : ¬ (54 ≤ f.size ∧ f.size ≤ 1514) → KeepsRegs [0,4] x.regs y.regs

theorem Exit.after (h : Exit cfg f x y) (m : Matches y z) : Exit cfg f x z :=
  ⟨h.toReturned.after m,fun valid => (h.checked valid).after m,
    fun bad => by rw [m.regs]; exact h.short bad⟩

theorem fullCall (h : RunService.Payload x.ram id off f)
    (hid : id < 32) (fits : off + f.size ≤ 2048)
    (ins : Installed x.ram cfg) (present : Present x.ram)
    (ip : x.pc = 0x207560) (data : x.regs[6] = ptr id off) (config : x.regs[7] = cfgPtr)
    (len : x.regs[2].toNat = f.size)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Leaf (RxPost.Buffer id) (callPCs f.size) x (Exit cfg f x) := by
  unfold callPCs
  split
  · next ok =>
      exact (validCall h hid fits ok.1 ok.2 ins present ip data config len stack ret).weaken
        fun _ out => ⟨out.toReturned,fun _ => out,fun bad => False.elim (bad ok)⟩
  · next bad =>
      have short : ¬ (54 ≤ x.regs[2].toNat ∧ x.regs[2].toNat ≤ 1514) := by rw [len]; exact bad
      exact (rejectLeaf _ ip short stack ret).weaken
        fun _ out => ⟨out.returned cfg bad,fun ok => False.elim (bad ok),fun _ => out.keep⟩

end Kernel.Proofs.Direct.IngressFilter
