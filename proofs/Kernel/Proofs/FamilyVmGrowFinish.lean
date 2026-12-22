import Kernel.Proofs.FamilyVmGrowTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat role_inside)
open Kernel.Proofs.Direct.UserAlloc (kept brkArea BrkBounds brkStart brkCur)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell stateCell state_field rax_nat Reply)
open SlotModel.UserAlloc.Brk (allowed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {x u y : View} {m : Ram} {v : Addr}

structure GrowPosted (s : Fin 16) (u : View) (v : Addr) (z : View) : Prop extends AtSchedule z where
  value : WordAt z.ram (raxCell s) v
  frame : Frame (fun p => kept s p ∧ offResult s p ∧ Inputs p) u.ram z.ram
  start : brkStart z.ram s = brkStart u.ram s
  cur : brkCur z.ram s = v

omit [Kernel.Proofs.NetworkConfig] in
theorem brkStore (s : Fin 16) (m : Ram) (v : Addr) :
    Frame (kept s) m (memStore m (fieldAddr s 0x2f0) v) := by
  have pos := field_nat s (off := 0x2f0) (by decide)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  apply hp.2.1
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem startStore (s : Fin 16) (m : Ram) (v : Addr) :
    brkStart (memStore m (fieldAddr s 0x2f0) v) s = brkStart m s := by
  have p1 := field_nat s (off := 0x2e8) (by decide)
  have p2 := field_nat s (off := 0x2f0) (by decide)
  exact read_past _ _ _ _ _ ⟨by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem brkOffResult (s : Fin 16) (off : Nat) (lo : 0x2e8 ≤ off) (hi : off ≤ 0x2f0) :
    Inside (offResult s) (fieldAddr s off) 8 := by
  have pos := field_nat s (off := off) (by omega)
  have ra := rax_nat s
  exact ⟨by omega,by omega,fun q l u => by unfold offResult Window; omega⟩

theorem growFinishJ (r : Started s 18 x u) (h : GrowAt s u y) (g : GrowInv s u y.ram)
    (nb : u.regs[6] ≠ KernelObjects.Dispatch.kBlock) :
    JRun s 24 y (fun z => GrowPosted s u u.regs[6] z ∧ Frame BootPT.area y.ram z.ram) := by
  have sl := s.isLt
  obtain ⟨bx,r12,r13,r14,r15,bp,ra⟩ := growWords g r.ret
  refine (JRun.cert s (Registry.PC.Journal.Checked.Vm.growCommit h)).bind (m := 22) fun y1 c => ?_
  obtain ⟨pc1,sp1,ax1,_,_,_,_,_,_,ram1⟩ := c
  have past (a : Addr) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
      memLoad y1.ram a 64 = memLoad y.ram a 64 := by
    rw [ram1]
    exact pastField a lo hi _
  refine (JRun.cert s (Registry.PC.Journal.Checked.Vm.growRestore (s := s) (u := u) pc1 sp1
    ((past _ (by decide) (by decide)).trans bx) ((past _ (by decide) (by decide)).trans r12)
    ((past _ (by decide) (by decide)).trans r13) ((past _ (by decide) (by decide)).trans r14)
    ((past _ (by decide) (by decide)).trans r15) ((past _ (by decide) (by decide)).trans bp)
    ((past _ (by decide) (by decide)).trans ra))).bind (m := 14) fun y2 ret => ?_
  have reply : Reply s y2 :=
    ⟨ret.pc,ret.sp,ret.bx.trans r.dispatch.bx,ret.r15.trans r.dispatch.index⟩
  have outer : memLoad y2.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ret.ram,past _ (by decide) (by decide)]
    refine (g.frame.load ⟨by decide,by decide,fun q lo hi => ?_⟩).trans r.dispatch.outer
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨kept.caller s (by unfold Window; omega),stackInput (by omega) (by omega)⟩
  have live : memLoad y2.ram (stateCell s) 32 = 1 := by
    have p1 := field_nat s (off := 688) (by decide)
    have p2 := field_nat s (off := 0x2f0) (by decide)
    rw [ret.ram,ram1,state_field,read_past _ _ _ _ _ ⟨by omega,by omega,by omega⟩]
    refine (g.frame.load ?_).trans (by rw [← state_field]; exact r.dispatch.live)
    refine ⟨by omega,by omega,fun q lo hi => ⟨kept.role s ?_,?_⟩⟩
    · exact (role_inside s (off := 688) (by decide) (by decide)).2.2 q lo hi
    · apply FsRun.Records.input
      unfold FsRun.Records
      omega
  have value : y2.regs[0] = u.regs[6] := ret.value.trans ax1
  refine (JRun.cert s (toJournal (SysTransition.History.Safe.Reply.nonblocking reply outer live
    (by rw [value]; exact nb)))).weaken ?_
  rintro z ⟨sched,eq⟩
  rw [value] at eq
  have store : Frame (offResult s) y2.ram z.ram := eq.symm ▸ storeResult s y2.ram u.regs[6]
  have y12 : y2.ram = memStore y.ram (fieldAddr s 0x2f0) u.regs[6] := ret.ram.trans ram1
  refine ⟨⟨sched,?_,?_,?_,?_⟩,?_⟩
  · rw [eq]
    exact WordAt.write _ _ _
  · have f2 : Frame (kept s) y.ram y2.ram := by
      rw [y12]
      exact brkStore s y.ram u.regs[6]
    exact (g.frame.mono fun _ h => ⟨h.1,h.2.2⟩).trans
      ((f2.mono fun _ h => h.1).trans (store.mono fun _ h => h.2.1))
  · have st : brkStart z.ram s = brkStart y2.ram s := store.load (brkOffResult s 0x2e8 (by decide) (by decide))
    rw [st,y12,startStore]
    exact g.brk.load ⟨by have := field_nat s (off := 0x2e8) (by decide); omega,
      by have := field_nat s (off := 0x2e8) (by decide); omega,fun q lo hi => by
        have := field_nat s (off := 0x2e8) (by decide)
        unfold brkArea Window; omega⟩
  · have cu : brkCur z.ram s = brkCur y2.ram s := store.load (brkOffResult s 0x2f0 (by decide) (by decide))
    rw [cu,y12]
    exact word64_at _ _ _
  · have pos := field_nat s (off := 0x2f0) (by decide)
    have ra := rax_nat s
    have f2 : Frame BootPT.area y.ram y2.ram := by
      rw [y12]
      refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
      intro p hp lo hi
      unfold BootPT.area at hp
      omega
    exact f2.trans (store.mono fun p hp => by unfold offResult Window; unfold BootPT.area at hp; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem GrowPosted.bounds (h : GrowPosted s u u.regs[6] y) (b : BrkBounds u.ram s) (ok : allowed s u) :
    BrkBounds y.ram s :=
  ⟨by rw [h.start]; exact b.lo,by rw [h.start,h.cur]; exact ok.1,by rw [h.cur]; exact ok.2⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
