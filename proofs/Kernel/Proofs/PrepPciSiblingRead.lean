import Kernel.Proofs.PrepPciIO
import Kernel.Proofs.PortCodecSibling
import Kernel.Proofs.PortCodecCfg

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {g : Setup} {x y z t : View} {ret : Addr} {j : Nat} {a : UInt32}

theorem sibling_slot (outer : PortCodec.Sibling j ret x y)
    (start : PortCodec.CfgSetup j y z)
    (finish : PortCodec.CfgReturn {z with pc := 0x2074da} t)
    (back : Low x.ram) : ReturnSlot x ret t := by
  have fst : Kept 0x123fec0 x.ram y.ram := by
    rw [outer.ram]
    exact (Kept.refl _ back).push _ _ (by decide)
  have snd : Kept 0x123feb8 y.ram z.ram := start.kept fst.back
  have mem : t.ram = z.ram := finish.ram
  refine ⟨finish.sp,?_,?_,?_⟩
  · rw [mem,snd.load 0x123feb8 (by decide),outer.ram]
    exact read_back _ _ _ (by decide) (by decide)
  · have keep := finish.keeps outer.sp start rfl (Kept.refl _ snd.back)
    exact (outer.keep.mono (by simp)).trans (keep.mono (by simp))
  · rw [mem]
    exact fst.trans (snd.raise (by decide))

variable [Kernel.Proofs.NetworkConfig]

theorem read_sibling (outer : PortCodec.Sibling j ret x y)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) (ok : inText ret)
    (lo : 1 ≤ j) (hi : j < 32) :
    Block g y (query a) (fun t p =>
      IOResult x ret ((query (siblingAddr j)).read g.h) t ∧ p = query (siblingAddr j)) := by
  have low : Low y.ram := by rw [outer.ram]; exact LoaderSpan.backed_store back _ _
  have sel := (sibling_selector lo hi).1
  refine Block.cert (PortCodec.cfgSetup outer.ip outer.sp outer.di outer.si low) ?_
  intro z start
  refine Block.outl 0xcf8 (siblingAddr j) start.ip start.dx start.eax
    (select (query a) (siblingAddr j) sel) ?_
  refine Block.cert (PortCodec.cfgReturn (x := {z with pc := 0x2074da}) rfl start.sp
    (start.kept low).back start.saved.1) ?_
  intro t finish
  have slot := sibling_slot outer start finish back
  refine Block.inl finish.ip finish.dx sel ?_
  let value := (query (siblingAddr j)).read g.h
  refine Block.cert ((slot.input value).exit (v := value) sp ip2074eb rfl ok (by simp)) ?_
  exact fun out => Block.done ⟨out,rfl⟩

theorem first_sibling (ip : x.pc = 0x20b3aa) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x (query a) (fun t p =>
      IOResult x 0x20b3b6 ((query (siblingAddr 1)).read g.h) t ∧ p = query (siblingAddr 1)) :=
  Block.cert (PortCodec.firstSibling ip sp back) fun outer =>
    read_sibling outer sp back (by unfold inText; decide) (by decide) (by decide)

theorem next_sibling (ip : x.pc = 0x20b3d2) (sp : x.sp = 0x123fec0)
    (bx : x.regs[3] = bump (endpoint + j*8)) (lo : 1 ≤ j) (hi : j < 32) (back : Low x.ram) :
    Block g x (query a) (fun t p =>
      IOResult x 0x20b3db ((query (siblingAddr j)).read g.h) t ∧ p = query (siblingAddr j)) :=
  Block.cert (PortCodec.nextSibling ip sp bx hi back) fun outer =>
    read_sibling outer sp back (by unfold inText; decide) lo hi

end Kernel.Proofs.Direct.PrepPci
