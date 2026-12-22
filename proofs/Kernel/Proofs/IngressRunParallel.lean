import Kernel.Proofs.IngressRunEither
import Kernel.Proofs.IngressRunControl

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PacketFilter Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace IngressFilter
variable {a b l r : View} {f g : ByteArray} {cfg : FilterConfig} {m m' : Ram}

theorem Installed.frame (ins : Installed m cfg) (fr : Frame Inputs m m') : Installed m' cfg := by
  have inside : Inside Inputs cfgPtr 22 := by
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    change 0x62a9c0 ≤ p.toNat at lo
    change p.toNat < 0x62a9c0 + 22 at hi
    exact .inl (.inl (by omega))
  refine ⟨fun k hi => ?_,fun k hi => ?_,?_,?_,?_⟩
  · exact (fr _ (inside.byte (0+k) (by omega))).trans (ins.peer k hi)
  · exact (fr _ (inside.byte (6+k) (by omega))).trans (ins.self k hi)
  · exact (congrArg (fun v : BitVec 32 => low32 (v.setWidth 64))
      (fr.load (n := 32) (inside.sub 12 4 (by decide)))).trans ins.host
  · exact (congrArg (fun v : BitVec 32 => low32 (v.setWidth 64))
      (fr.load (n := 32) (inside.sub 16 4 (by decide)))).trans ins.provider
  · exact (congrArg (fun v : BitVec 16 => low32 (v.setWidth 64))
      (fr.load (n := 16) (inside.sub 20 2 (by decide)))).trans ins.port

theorem Exit.agree (left : Exit cfg f a l) (right : Exit cfg g b r)
    (same : b.regs = a.regs) (size : f.size = g.size) : KeepsRegs [0] l.regs r.regs := by
  intro j hj nonzero
  by_cases stack : j = 4
  · subst j
    change r.sp = l.sp
    rw [right.sp,left.sp,View.sp,View.sp,View.reg,View.reg,same]
  by_cases valid : 54 ≤ f.size ∧ f.size ≤ 1514
  · have hl := left.checked valid
    have hr := right.checked (by rw [← size]; exact valid)
    by_cases changed : j = 1 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11
    · rcases changed with rfl|rfl|rfl|rfl|rfl|rfl
      · rw [hl.one,hr.one]
      · rw [hl.seven,hr.seven,size]
      · rw [hl.eight,hr.eight]
      · rw [hl.nine,hr.nine]
      · rw [hl.ten,hr.ten]
      · rw [hl.eleven,hr.eleven,size]
    have free : j ∉ [0,1,4,7,8,9,10,11] := by simp at nonzero changed ⊢; omega
    rw [right.keep j hj free,left.keep j hj free,same]
  · have free : j ∉ [0,4] := by simp at nonzero ⊢; omega
    rw [right.short (by rw [← size]; exact valid) j hj free,left.short valid j hj free,same]

end IngressFilter

namespace RunIngress
open IngressFilter
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y boot : PlatformState} {f g : ByteArray} {k p : Nat} {whole : Bool}
  {J : Strengthening} {c d : RxCompletion} {a b l r : View}

variable [Kernel.Proofs.NetworkConfig]

theorem Pair.matchInput (pair : Pair J w e rx sig boot k x y) (same : CpuEq x y) :
    Matches (view x) (view y) := by
  refine ⟨(congrArg (·.RIP) same).symm,(congrArg (·.GPR) same).symm,
    (congrArg (·.RFLAGS) same).symm,?_⟩
  exact fun q hq => (pair.ram.1 q (support_public q (.inr (.inr hq)))).symm

theorem ReadPair.parallel (h : ReadPair w x y p c d f g whole) (mt : Matches (view x) (view y))
    (ins : Installed x.cpu.external (effectiveCfg pin w.deviceMac)) (present : Present x.cpu.external)
    (ip : (view x).pc = 0x207560) (data : x.cpu.GPR[6] = ptr c.id c.metadata.offset.toNat)
    (config : x.cpu.GPR[7] = cfgPtr) (len : x.cpu.GPR[2].toNat = f.size)
    (stack : Inside Inputs (view x).sp 8) (ret : memLoad x.cpu.external (view x).sp 64 = 0x2097bd) :
    Leaf (RxPost.Buffer c.id) (callPCs f.size) (view x)
        (Exit (effectiveCfg pin w.deviceMac) f (view x)) ∧
    Leaf (RxPost.Buffer c.id) (callPCs f.size) (view y)
        (Exit (effectiveCfg pin w.deviceMac) g (view y)) := by
  refine ⟨fullCall h.bytes h.idBound h.fits ins present ip data config len stack ret,?_⟩
  have sp : (view y).sp = (view x).sp := by rw [View.sp,View.sp,View.reg,View.reg,mt.regs]
  rw [h.size]
  refine fullCall h.other h.idBound (by rw [← h.size]; exact h.fits) (ins.frame mt.mem)
    (fun q hq => by rw [mt.mem q hq]; exact present q hq) (mt.pc.trans ip) ?_ ?_ ?_
    (sp.symm ▸ stack) ?_
  · rw [mt.regs]; exact data
  · rw [mt.regs]; exact config
  · rw [mt.regs,← h.size]; exact len
  · rw [sp,mt.mem.load (n := 64) stack]; exact ret

theorem ReadPair.exits (h : ReadPair w x y p c d f g whole)
    (left : Exit (effectiveCfg pin w.deviceMac) f a l)
    (right : Exit (effectiveCfg pin w.deviceMac) g b r)
    (same : b.regs = a.regs) (flag : a.regs[15] = if whole then 1 else 0) :
    KeepsRegs [0] l.regs r.regs ∧ maskAt l = maskAt r ∧
      (maskAt l ≠ 0 → f = g ∧ accept w f = true) :=
  ⟨left.agree right same h.size,h.caller left.toReturned right.toReturned flag
    (by rw [same]; exact flag)⟩

end RunIngress
end Kernel.Proofs.Direct
