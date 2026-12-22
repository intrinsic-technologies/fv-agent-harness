import Kernel.Proofs.PrepPciBranch
import Kernel.Proofs.PrepPciConfig

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Survey (m : Ram) (fall : Addr) (P : Prop) (x : View) (p : Pci) : Prop where
  sp : x.sp = 0x123fec0
  bx : x.regs[3] = 0
  kept : Kept 0x123fec0 m x.ram
  reset : ∃ a, p = query a
  out : (x.pc = fall ∧ P) ∨ (x.pc = 0x20b6cd ∧ ¬ P)

def Walk (g : Setup) (pc fall : Addr) (P : Prop) : Prop :=
  ∀ ⦃x : View⦄ ⦃a : UInt32⦄, x.pc = pc → x.sp = 0x123fec0 → x.regs[3] = 0 → Low x.ram →
    Block g x (query a) (Survey x.ram fall P)

variable {g : Setup} {x y : View} {m : Ram} {p : Pci} {a : UInt32}
variable {pc mid fall : Addr} {P Q : Prop} {c : Check}

theorem Survey.append (out : Survey m mid P x p) (tail : Walk g mid fall Q) :
    Block g x p (Survey m fall (P ∧ Q)) := by
  rcases out.out with ⟨ip,ok⟩ | ⟨ip,bad⟩
  · obtain ⟨latch,rfl⟩ := out.reset
    refine Block.weaken (tail ip out.sp out.bx out.kept.back) ?_
    intro y r next
    refine ⟨next.sp,next.bx,out.kept.trans next.kept,next.reset,?_⟩
    rcases next.out with ⟨atNext,pass⟩ | ⟨reject,fail⟩
    · exact .inl ⟨atNext,ok,pass⟩
    · exact .inr ⟨reject,fun h => fail h.2⟩
  · exact Block.done ⟨out.sp,out.bx,out.kept,out.reset,.inr ⟨ip,fun h => bad h.1⟩⟩

theorem Walk.andThen (first : Walk g pc mid P) (tail : Walk g mid fall Q) :
    Walk g pc fall (P ∧ Q) :=
  fun {_ _} ip sp bx back => Block.bind (first ip sp bx back) fun out => out.append tail

theorem test_read (code : c.Code pc fall) (ip : x.pc = pc)
    (eax : x.regs[0] = ((query a).read g.h).toBitVec.setWidth 64)
    (sp : x.sp = 0x123fec0) (bx : x.regs[3] = 0) (kept : Kept 0x123fec0 m x.ram) :
    Block g x (query a) (Survey m fall (c.accept ((query a).read g.h).toBitVec)) := by
  refine Block.cert (Check.branch (value := ((query a).read g.h).toBitVec) code ip eax) ?_
  intro y tested
  exact Block.done ⟨(tested.keep 4 (by decide) (by decide)).trans sp,
    (tested.keep 3 (by decide) (by decide)).trans bx,
    by rw [tested.ram]; exact kept,⟨a,rfl⟩,tested.out⟩

theorem Walk.test (g : Setup) (read : ReadCode pc a) (code : c.Code (pc+25) fall) :
    Walk g pc fall (c.accept ((query a).read g.h).toBitVec) := by
  intro x latch ip sp bx back
  refine Block.bind (read.run (g := g) (p := query latch) ip sp back) ?_
  rintro y p ⟨out,rfl⟩
  exact test_read (a := a) code out.ip out.eax out.sp
    ((out.keep 3 (by decide) (by decide)).trans bx) out.kept

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20b124 : PrepCert.Site 0x20b124 (Form.xor32 0xdb) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.xor32_local _,by decide +kernel,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem clear_bx {w : InitialWorld} {l : Loader}
    (site : PrepCert.Site pc (Form.xor32 0xdb)) (ip : x.pc = pc) (ok : inText (pc+2)) :
    PrepCert.Cert w l 1 x (fun y => y.pc = pc+2 ∧ y.regs = Vector.set x.regs 3 0 ∧ y.ram = x.ram) := by
  refine PrepCert.Cert.issue site ip trivial fun q => ⟨?_,trivial,.done ⟨?_,?_,rfl⟩⟩
  · change inText (x.pc+2)
    rwa [ip]
  · exact congrArg (· + (2#64)) ip
  · simp only [Effect.apply,Form.xor32,show modrmReg 0xdb = modrmRm 0xdb from rfl,Form.xor_self]
    rfl

theorem endpoint_test (ip : x.pc = 0x20b10b) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {} (Survey x.ram 0x20b131 (((query 0x80300000).read g.h).toBitVec = 0xec201d0f)) := by
  refine Block.bind (read_20b10b.run (g := g) (p := {}) ip sp back) ?_
  rintro y p ⟨out,rfl⟩
  refine Block.cert (clear_bx ip20b124 out.ip (by unfold inText; decide)) ?_
  rintro z ⟨pc,regs,mem⟩
  refine test_read (a := 0x80300000) check_20b126 pc ?_ ?_ ?_ ?_
  · simpa [regs,query] using out.eax
  · change z.regs[4] = _
    simpa [regs] using (show y.regs[4] = _ from out.sp)
  · simp [regs]
  · rw [mem]
    exact out.kept

theorem topology (ip : x.pc = 0x20b10b) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {} (Survey x.ram 0x20b3a8 (Tests g.h)) := by
  refine Block.bind (endpoint_test (g := g) ip sp back) ?_
  intro y p out
  exact out.append <|
    (Walk.test g read_20b131 check_20b14a).andThen <|
    (Walk.test g read_20b155 check_20b16e).andThen <|
    (Walk.test g read_20b179 check_20b192).andThen <|
    (Walk.test g read_20b1a2 check_20b1bb).andThen <|
    (Walk.test g read_20b1c6 check_20b1df).andThen <|
    (Walk.test g read_20b1e8 check_20b201).andThen <|
    (Walk.test g read_20b211 check_20b22a).andThen <|
    (Walk.test g read_20b23a check_20b253).andThen <|
    (Walk.test g read_20b25d check_20b276).andThen <|
    (Walk.test g read_20b286 check_20b29f).andThen <|
    (Walk.test g read_20b2aa check_20b2c3).andThen <|
    (Walk.test g read_20b2ce check_20b2e7).andThen <|
    (Walk.test g read_20b2f2 check_20b30b).andThen <|
    (Walk.test g read_20b316 check_20b32f).andThen <|
    (Walk.test g read_20b33f check_20b358).andThen <|
    (Walk.test g read_20b363 check_20b37c).andThen <|
    Walk.test g read_20b384 check_20b39d

end Kernel.Proofs.Direct.PrepPci
