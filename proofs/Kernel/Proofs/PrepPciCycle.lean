import Kernel.Proofs.PrepPciCycleSites
import Kernel.Proofs.PrepPciWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

inductive Cycle
  | original
  | sizing
  | restored
  | mapped

namespace Cycle

def start : Cycle → Addr
  | .original => 0x20b415
  | .sizing => 0x20b4a3
  | .restored => 0x20b53c
  | .mapped => 0x20b5e0

def head : Cycle → Addr
  | .original => 0x20b41c
  | .sizing => 0x20b4aa
  | .restored => 0x20b544
  | .mapped => 0x20b5e7

def body : Cycle → Addr
  | .original => 0x20b425
  | .sizing => 0x20b4b3
  | .restored => 0x20b54d
  | .mapped => 0x20b5f0

def inp : Cycle → Addr
  | .original => 0x20b431
  | .sizing => 0x20b4bf
  | .restored => 0x20b55a
  | .mapped => 0x20b5fc

def adv : Cycle → Addr
  | .original => 0x20b43b
  | .sizing => 0x20b4c9
  | .restored => 0x20b564
  | .mapped => 0x20b606

def cmp : Cycle → Addr
  | .original => 0x20b442
  | .sizing => 0x20b4d0
  | .restored => 0x20b56d
  | .mapped => 0x20b60d

def stop : Cycle → Addr
  | .original => 0x20b44c
  | .sizing => 0x20b4da
  | .restored => 0x20b577
  | .mapped => 0x20b617

def table : Cycle → List UInt32
  | .original | .restored => resetBars
  | .sizing => masks
  | .mapped => placed

def index (r : Cycle) (rs : Regs) : Addr :=
  match r with
  | .restored => rs[12]
  | _ => rs[14]

def addr (r : Cycle) (rs : Regs) : Addr :=
  match r with
  | .restored => rs[14]
  | _ => rs[3]

structure Held (r : Cycle) (x y : View) : Prop where
  sp : y.sp = x.sp
  status : y.regs[15] = x.regs[15]
  bx : r = .restored → y.regs[3] = x.regs[3]

variable {r : Cycle} {x y z : View} {g : Setup} {i : Nat} {a : UInt32} {bars : List UInt32}

omit [Kernel.Proofs.NetworkConfig] in
theorem Held.trans (h : r.Held x y) (k : r.Held y z) : r.Held x z :=
  ⟨k.sp.trans h.sp,k.status.trans h.status,fun eq => (k.bx eq).trans (h.bx eq)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem held_io (r : Cycle) (keep : KeepsRegs [0,2,6,7] x.regs y.regs) : r.Held x y :=
  ⟨keep 4 (by decide) (by decide),keep 15 (by decide) (by decide),
    fun _ => keep 3 (by decide) (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem index_io (r : Cycle) (keep : KeepsRegs [0,2,6,7] x.regs y.regs) :
    r.index y.regs = r.index x.regs := by
  cases r <;> first | exact keep 12 (by decide) (by decide) | exact keep 14 (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem addr_io (r : Cycle) (keep : KeepsRegs [0,2,6,7] x.regs y.regs) :
    r.addr y.regs = r.addr x.regs := by
  cases r <;> first | exact keep 3 (by decide) (by decide) | exact keep 14 (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem imm20b54d : Immediate 0x20b54d 0xbf 0xcf8 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem call20b555 : CallCode 0x20b555 0x2074d5 := by decide +kernel

def restoredArgs (x : View) : View :=
  ⟨0x20b555,(Vector.set x.regs 7 0xcf8).set 6 ((x.regs[14].setWidth 32).setWidth 64),
    x.flags,x.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem restoredArgs_cert {w : InitialWorld} {l : Loader} (ip : x.pc = 0x20b54d) :
    PrepCert.Cert w l 2 x (fun y => y = restoredArgs x) := by
  refine imm20b54d.cert (by decide) ip ?_
  refine PrepCert.Cert.issue ip20b552 rfl trivial fun _ => ⟨?_,trivial,.done ?_⟩
  · change inText 0x20b555
    unfold inText; decide
  · let rs := Vector.set x.regs 7 (0xcf8#64)
    change (⟨0x20b555,rs.set 6 ((rs[14].setWidth 32).setWidth 64),x.flags,x.ram⟩ : View) = _
    simp [rs,restoredArgs]

theorem latch (r : Cycle) (ip : x.pc = r.body) (sp : x.sp = 0x123fec0)
    (back : Low x.ram) (bx : r.addr x.regs = (barAddr i).toBitVec.setWidth 64) (hi : i < 6) :
    Block g x {latch := a,bars} (fun y p =>
      IOResult x r.inp (barAddr i) y ∧ p = barState i bars) := by
  cases r with
  | original =>
    have sel : SelectBX 0x20b425 := ⟨by decide +kernel,ip20b42a,by decide +kernel⟩
    exact sel.run (i := i) ip sp back bx hi
  | sizing =>
    have sel : SelectBX 0x20b4b3 := ⟨by decide +kernel,ip20b4b8,by decide +kernel⟩
    exact sel.run (i := i) ip sp back bx hi
  | mapped =>
    have sel : SelectBX 0x20b5f0 := ⟨by decide +kernel,ip20b5f5,by decide +kernel⟩
    exact sel.run (i := i) ip sp back bx hi
  | restored =>
    refine Block.exactView (restoredArgs_cert ip) ?_
    have keep : KeepsRegs [0,2,6,7] x.regs (restoredArgs x).regs := by
      intro k hk hk'
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk'
      simp (disch := omega) only [restoredArgs,Vector.getElem_set_ne]
    have st : (restoredArgs x).sp = 0x123fec0 := (keep 4 (by decide) (by decide)).trans sp
    refine Block.weaken (call20b555.output (g := g) (port := 0xcf8) (v := barAddr i) rfl st back ?_ ?_
      (select {latch := a,bars} (barAddr i) (bar_selected hi bars))) ?_
    · simp [restoredArgs]
    · change x.regs[14] = _ at bx
      simp [restoredArgs,bx]
    · rintro t q ⟨out,eq⟩
      exact ⟨out.prepend keep (.refl _ back) rfl,eq⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem input (r : Cycle) :
    Immediate r.inp 0xbf 0xcfc ∧ CallCode (r.inp+5) 0x2074e8 ∧ r.inp+10 = r.adv := by
  cases r <;> decide +kernel

theorem read (r : Cycle) (ip : x.pc = r.body) (sp : x.sp = 0x123fec0)
    (back : Low x.ram) (bx : r.addr x.regs = (barAddr i).toBitVec.setWidth 64) (hi : i < 6) :
    Block g x {latch := a,bars} (fun y p =>
      IOResult x r.adv (bars.getD i 0) y ∧ p = barState i bars) := by
  refine Block.bind (r.latch (g := g) (a := a) (bars := bars) ip sp back bx hi) ?_
  rintro y p ⟨out,rfl⟩
  obtain ⟨di,call,eq⟩ := r.input
  refine Block.weaken (read_selected (g := g) di call out.ip out.sp out.kept.back (bar_selected hi bars)) ?_
  rintro z q ⟨value,done⟩
  rw [bar_read hi] at value
  exact ⟨value.prepend out.keep out.kept eq,done⟩

end Cycle
end Kernel.Proofs.Direct.PrepPci
