import Harness.Proofs.VmMapProbe
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

variable {saved : Word}

def mapMask (s : Fin 16) (i : Nat) (sp : Word) (y : Nat) :=
  localStack sp y ∨ area (physAt s i) 4096 y ∨ pairMask s (pteAt s i) y

structure Installed (r : KernelRun) (l : Nat) (s : Fin 16) (i : Nat) (old : Word) : Prop where
  entry : D r l (pteAt s i) 64 = physAt s i ||| 0x67
  pages : mappedCount r l s = old + 1
  zero : Zeroed (M r l) (physAt s i) 4096
  paths : kernelPaths s (M r l)

theorem Installed.after {old : Word} (ins : Installed r k slot i old)
    (tr : Trail r k l noWrite) (lt : i < 16384) :
    Installed r l slot i old := by
  have lo : 2^32 ≤ (c6iMetalLayout.slotBase slot).toNat ∧
      (c6iMetalLayout.slotBase slot).toNat + 0x4000000 ≤ 2^38 :=
    (by decide +kernel : ∀ j : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase j).toNat ∧
      (c6iMetalLayout.slotBase j).toNat + 0x4000000 ≤ 2^38) slot
  have pos : (physAt slot i).toNat = (c6iMetalLayout.slotBase slot).toNat + i*4096 :=
    (pageBudget slot i lt).1
  have high := tr.high (fun _ z => False.elim z)
  refine ⟨(sameHighWord tr lt slot (fun _ _ z => z)).trans ins.entry,
    (countRead tr slot).trans ins.pages,?_,kernelPathsOfTrail ins.paths tr (fun _ z => False.elim z)⟩
  intro j hj
  have far : remoteByte (physAt slot i + num j) := by
    right
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [high _ far]
  exact ins.zero j hj

structure ZeroArgs (r : KernelRun) (k : Nat) (s : Fin 16) (i : Nat) (saved : Word) : Prop where
  ptr : R r k 7 = physAt s i
  bx : R r k 3 = Transfer.ptBase s
  r14 : R r k 14 = num i
  r15 : R r k 15 = proc s
  r12 : R r k 12 = physAt s i
  r13 : R r k 13 = saved

theorem mapCallZero (o : Ordinary r) (h : Here r k root 0x205468)
    (room : Room sp 16) (data : MapData r k root slot i) (regs : MapRegs r k slot i sp saved) :
    Walk r k (k+7) root 0x206f40 (localStack sp) ∧ R r (k+7) 4 = down sp 8 ∧
    Contains (M r (k+7)) (down sp 8) 0x205485 ∧ ZeroArgs r (k+7) slot i saved := by
  have a : Put r k root 0x20546b 14 (R r k 6) := put h.bank
    (Channel.mov64RRStep o h.dest 0x49 0xf6 (by decide) rfl bytes205468)
  have b : Put r (k+1) root 0x20546f 14 (R r (k+1) 14 >>> 12) := put a.atEnd.bank
    (Trap.shr64Imm8Step o a.atEnd.dest 0x49 0xee 12 (by decide) rfl rfl bytes20546b).1
  have tr₁ := a.trail.trans b.trail
  have row := data.row.preserve (mem' := M r (k+2)) (fun x hx => tr₁.below x (by omega))
  have index : R r (k+2) 0 = num slot.val := by
    rw [b.other 0 (by decide),a.other 0 (by decide),regs.ax]; rfl
  have c : Put r (k+2) root 0x205477 6 (physAt slot i) := by
    have rd : Backed (M r (k+2)) ((R r (k+2) 0 <<< 3) + 0x20d020) 8 := by
      rw [index]; exact row.baseRead
    have v : Put r (k+2) root 0x205477 6
        (R r (k+2) 6 + D r (k+2) ((R r (k+2) 0 <<< 3) + 0x20d020) 64) :=
      put b.atEnd.bank (pageStart o b.atEnd.dest bytes20546f rd)
    have base : D r (k+2) ((num slot.val <<< 3) + 0x20d020) 64 = c6iMetalLayout.slotBase slot := row.slotBase
    rw [index,base,b.other 6 (by decide),a.other 6 (by decide),regs.si,physOffset slot data.lt] at v
    exact v
  have d : Put r (k+3) root 0x20547a 15 (R r (k+3) 7) := put c.atEnd.bank
    (Channel.mov64RRStep o c.atEnd.dest 0x49 0xff (by decide) rfl bytes205477)
  have e : Put r (k+4) root 0x20547d 7 (R r (k+4) 6) := put d.atEnd.bank
    (Channel.mov64RRStep o d.atEnd.dest 0x48 0xf7 (by decide) rfl bytes20547a)
  have f : Put r (k+5) root 0x205480 12 (R r (k+5) 6) := put e.atEnd.bank
    (Channel.mov64RRStep o e.atEnd.dest 0x49 0xf4 (by decide) rfl bytes20547d)
  have pos : R r (k+6) 4 - 8 = down sp 8 := by
    rw [f.other 4 (by decide),e.other 4 (by decide),d.other 4 (by decide),c.other 4 (by decide),
      b.other 4 (by decide),a.other 4 (by decide),regs.ptr]; rfl
  have pass : Pushed r (k+6) root 0x206f40 (down sp 8) 0x205485 :=
    call o f.atEnd.dest pos (room.push f.atEnd.bank 8 (by decide)) 0x1abb bytes205480 (by decide)
  have g := pushed f.atEnd.bank pass
  have tr := (((tr₁.trans c.trail).trans d.trail).trans e.trail).trans f.trail
  have bot := room.lo
  refine ⟨⟨g.atEnd,tr.before (g.trail.widen ?_)⟩,g.ptr,g.top,?_,?_,?_,?_,?_,?_⟩
  · unfold area localStack; rw [room.downNat 8 (by decide)]; omega
  · rw [g.other 7 (by decide),f.other 7 (by decide),e.val,d.other 6 (by decide),c.val]
  · rw [g.other 3 (by decide),f.other 3 (by decide),e.other 3 (by decide),d.other 3 (by decide),
      c.other 3 (by decide),b.other 3 (by decide),a.other 3 (by decide),regs.bx]
  · rw [g.other 14 (by decide),f.other 14 (by decide),e.other 14 (by decide),d.other 14 (by decide),
      c.other 14 (by decide),b.val,a.val,regs.si,(vaOffset i data.lt).2.2.1]
  · rw [g.other 15 (by decide),f.other 15 (by decide),e.other 15 (by decide),d.val,
      c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),regs.di]
  · rw [g.other 12 (by decide),f.val,e.other 6 (by decide),d.other 6 (by decide),c.val]
  · rw [g.other 13 (by decide),f.other 13 (by decide),e.other 13 (by decide),d.other 13 (by decide),
      c.other 13 (by decide),b.other 13 (by decide),a.other 13 (by decide),regs.r13]

private theorem callZero (o : Ordinary r) (h : Here r k root 0x206f40)
    (data : MapData r k root slot i) (args : ZeroArgs r k slot i saved)
    (ptr : R r k 4 = sp) (room : Room sp 8) (top : Contains (M r k) sp 0x205485) :
    ∃ l, Walk r k l root 0x205485 (fun y => localStack sp y ∨ area (physAt slot i) 4096 y) ∧
      R r l 4 = sp+8 ∧ Zeroed (M r l) (physAt slot i) 4096 ∧ ZeroArgs r l slot i saved := by
  obtain ⟨body,ps,zero,_,regs⟩ := kzero_page o h data.direct data.page args.ptr ptr room top (by decide)
  exact ⟨_,body,ps,zero,(regs 7 (by decide) (by decide) (by decide)).trans args.ptr,
    (regs 3 (by decide) (by decide) (by decide)).trans args.bx,
    (regs 14 (by decide) (by decide) (by decide)).trans args.r14,
    (regs 15 (by decide) (by decide) (by decide)).trans args.r15,
    (regs 12 (by decide) (by decide) (by decide)).trans args.r12,
    (regs 13 (by decide) (by decide) (by decide)).trans args.r13⟩

theorem mapAllocate (o : Ordinary r) (h : Here r k root 0x205468) (room : Room sp 16)
    (data : MapData r k root slot i) (regs : MapRegs r k slot i sp saved) :
    ∃ l, Walk r k l root 0x205494 (mapMask slot i sp) ∧ R r l 4 = sp ∧ R r l 13 = saved ∧
      Installed r l slot i (mappedCount r k slot) := by
  obtain ⟨call,ps,top,args⟩ := mapCallZero o h room data regs
  have hi := room.hi
  have bot := room.lo
  have d := (data.low call.trail (by unfold localStack; omega)).1
  obtain ⟨l,run,stk,zero,post⟩ := callZero o call.atEnd d args ps (room.more 8 (by decide)) top
  have a := op205485 o run.atEnd
  have tr : Trail r k (l+1) (fun y => localStack sp y ∨ area (physAt slot i) 4096 y) := by
    apply Trail.after _ a.trail
    apply (call.trail.widen (fun _ z => Or.inl z)).trans
    apply run.trail.widen
    rintro y (hit|hit)
    · left
      unfold localStack at *
      rw [room.downNat 8 (by decide)] at hit
      omega
    · exact .inr hit
  have pageLo := data.page.lo
  have tab : kernelPaths slot (M r (l+1)) := by
    intro b hb
    apply (data.paths b hb).of_agree
    intro x hx
    have sep : 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 := hx.1
    exact tr.byte x (.inr (.inl hx.1)) (by unfold localStack area; omega)
  have pte := pteNat slot data.lt
  have rd := (movePte tr data.lt data.rd (by unfold localStack area; omega)).1
  have addr : R r (l+1) 3 + (R r (l+1) 14 <<< 3) + 0 = pteAt slot i := by
    rw [a.other 3 (by decide),a.other 14 (by decide),post.bx,post.r14,(vaOffset i data.lt).2.2.2]
    exact BitVec.add_zero _
  have c := mapCommit o a.atEnd data.base tab data.lt (a := pteAt slot i) rfl addr rd
    (by rw [a.other 15 (by decide),post.r15])
  have countAddr := fieldNat slot (j := 760) (by decide)
  have count : D r (l+1) (field slot 760) 64 = mappedCount r k slot :=
    tr.read _ _ (by omega) (by unfold area localStack; omega)
  refine ⟨_,⟨c.atEnd,(tr.widen ?_).trans (c.trail.widen ?_)⟩,?_,?_,?_,c.pages.trans (congrArg (· + 1) count),
    ?_,c.paths⟩
  · rintro y (s|p)
    · exact .inl s
    · exact .inr (.inl p)
  · exact fun _ hit => .inr (.inr hit)
  · rw [c.regs,a.other 4 (by decide),stk]; exact BitVec.sub_add_cancel _ _
  · rw [c.regs,a.other 13 (by decide),post.r13]
  · rw [c.entry,a.val,post.r12]
  · intro j hj
    have loc := data.page.addr hj
    have far : remoteByte (physAt slot i + num j) := .inr (by omega)
    rw [(a.trail.before c.trail).byte _ (.inr far) (by unfold pairMask area; omega)]
    exact zero j hj

end VmClock
end JobChannel.HTTPS.Agent.Low
