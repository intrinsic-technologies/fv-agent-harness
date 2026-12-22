import Kernel.Proofs.FamilyVmPhysMmapFix
import Kernel.Proofs.FamilyVmPhysGrowRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall raxCell rax_field AtSchedule)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Reply stateCell state_field)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Kernel.Proofs.Direct.Assembly (Here)
open SlotModel.UserAlloc.Brk (allowed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model b : PlatformState}
  {s : Fin 16} {t : Nat} {a d : PlatformState} {o : StepObs}

theorem PMmapTick.keep (hw : valid w) (h : PMmapTick w e sig model s t a d o) :
    Frame GuardBytes a.cpu.external d.cpu.external ∧ d.cpu.CR3 = a.cpu.CR3 ∧ d.cpu.CPL = 0 := by
  rcases h with h | h | ⟨_,h⟩ | ⟨_,_,h⟩
  · exact h.keep
  · exact ⟨h.1.1.frame.mono fun _ hp => .inr (.inl hp),h.1.1.kernel.root,h.1.1.kernel.priv.2⟩
  · exact h.keep hw
  · exact h.keep hw

theorem PMmapTick.checked (hw : valid w) (h : PMmapTick w e sig model s t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o := by
  rcases h with h | h | ⟨_,h⟩ | ⟨_,_,h⟩
  · exact PLogR.checked hw h
  · exact Leaf.checked (P := HistKept) hw h
  · exact h.checked hw
  · exact h.checked hw

theorem PMmapTick.visitEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PMmapTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases h with h | h | ⟨_,h⟩ | ⟨_,_,h⟩
  · exact PLogR.visitEffects hb edge h
  · exact Leaf.visitEffects (P := HistKept) hb edge h
  · exact h.visitEffects hb edge zero
  · exact h.visitEffects hb edge zero

theorem mapHugePhysEdge (hw : valid w) {i : Nat} {m : Ram}
    (h : Selected.MapHugePhysTickS w e sig model s i m t a d o) : MapEdge w e sig t a d o :=
  have v := h.phys.vmLike hw
  ⟨v.roles,v.files,v.mxcsr,v.skip,fun _ => v.guarded,fun _ io => v.resources io,v.prior,v.tables⟩

def PMmapAll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) : Check := fun t a d o =>
  Registry.PC.Avoid.Step HistKept w e sig t a d o ∨ PMmapTick w e sig model s t a d o

theorem PMmapAll.edge (hw : valid w) (edge : Edge e sig t a d o) (h : PMmapAll w e sig model s t a d o) :
    MapEdge w e sig t a d o := by
  rcases h with h | h | h | ⟨_,h⟩ | ⟨_,_,h⟩
  · exact vmEdge edge (histStepVm (model := model) h)
  · exact vmEdge edge (PLogR.vm (model := model) h)
  · exact vmEdge edge (histVm (model := model) h)
  · exact mapPhysEdge hw h
  · exact mapHugePhysEdge hw h

theorem PMmapAll.checked (h : PMmapAll w e sig model s t a d o) : CheckedTick w e sig model t a d o := by
  rcases h with h | h | h | ⟨_,h⟩ | ⟨_,_,h⟩
  · exact (histStepVm (model := model) h).step.2
  · exact (PLogR.vm (model := model) h).step.2
  · exact (histVm (model := model) h).step.2
  · exact h.2.2.2.1
  · exact h.2.2.2.1
end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

theorem pmmapFinish {l4 : Nat} {c4 : PlatformState} {y : View} (he : EnvValid c6iMetalLayout e)
    (r : Started s 19 x u) (ex : SmallExit u y) (mt4 : Matches y (view c4)) (g4 : FixInv s u c4.cpu.external)
    (sel4 : Selected w e s c4) (dma4 : FlowCert.DmaBacked c4.cpu.external)
    (nb : u.regs[6] ≠ KernelObjects.Dispatch.kBlock) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m l4 c4 (fun l d =>
      Span e sig (PMmapTick w e sig model s) l4 c4 l d ∧ Selected w e s d ∧ Kept c4 d ∧ DataKept c4 d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d)) := by
  have fin := prunKept (k := l4) (sig := sig) he sel4 (Matches.refl _) (pmmapReturnJ r (ex.matches mt4) g4)
    (fun z c q mt ready => imageVia sel4.image (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PMmapTick w e sig model s) l4 c4 l d ∧ Selected w e s d ∧ Kept c4 d ∧ DataKept c4 d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
    (fin.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l3 c3} post3 => by
      obtain ⟨log3,_,sel3,k3,d3,y2,ret,mt3⟩ := post3
      have rep : Reply s (view c3) :=
        ⟨mt3.pc.trans ret.reply.pc,by rw [mt3.regs]; exact ret.reply.sp,
          by rw [mt3.regs]; exact ret.reply.bx,by rw [mt3.regs]; exact ret.reply.stride⟩
      have top : memLoad (view c3).ram 0x123ff48 64 = 0x2070b2 :=
        (mt3.mem.load ⟨by decide,by decide,fun q lo hi => by
          simp only [BitVec.reduceToNat] at lo hi
          exact stackInput (by omega) (by omega)⟩).trans ret.outer
      have ready : memLoad (view c3).ram (stateCell s) 32 = 1 := by
        have p1 := field_nat s (off := 688) (by decide)
        refine (mt3.mem.load ?_).trans ret.live
        rw [state_field]
        exact ⟨by omega,by omega,fun q lo hi => FsRun.Records.input (by unfold FsRun.Records; omega)⟩
      have v0 : (view c3).regs[0] = u.regs[6] := by rw [mt3.regs]; exact ret.value
      have value : (view c3).regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [v0]; exact nb
      have reply := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := l3) he rep top ready value
        sel3.ready sel3.kernel
      refine ⟨14,(reply.history.map (Q := PMmapTick w e sig model s)
        fun _ _ _ _ _ h => .inr (.inl h)).weaken ?_⟩
      rintro l' d ⟨rlog,_,_,_,rd,kcd,kp,dk,t,atS,tram,mtd⟩
      have path := rlog.map (Q := UserMap.ReloadEvent w e sig) fun _ _ _ _ _ h =>
        (histVm (model := c3) h).step.1
      have tbl : Frame BootPT.area c3.cpu.external d.cpu.external := by
        have st : Frame BootPT.area (view c3).ram t.ram := by
          rw [tram]
          exact raxTables s _ _
        exact st.trans (matchTables mtd)
      have seld : Selected w e s d :=
        ⟨rd,kcd,sel3.system.transfer kp.regs,rd.image sel3.image tbl,kp.root.trans sel3.root,
          UserMap.ReloadEvent.memory path sel3.ready rd kp sel3.memory,by rw [dk.debugctl]; exact sel3.off⟩
      have dma3 := pdmaSpan log3 dma4
      have dmad : FlowCert.DmaBacked d.cpu.external :=
        dmaSpan (model := c3) (rlog.map fun _ _ _ _ _ h => histVm (model := c3) h) dma3
      rw [v0] at tram
      exact ⟨(log3.map fun _ _ _ _ _ h => .inl (.inl h)).trans (rlog.map fun _ _ _ _ _ h => .inr (.inl h)),
        seld,k3.trans kp,d3.trans dk,dmad,t,mmapPostedOf ret g4 atS mt3.mem tram,mtd⟩)
  exact ⟨_,total⟩
end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

theorem psmallBody {i stop : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w) (sel : Selected w e s b)
    (r : Started s 19 x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (ar : Arena s x.ram) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (ff : FixedFits x i stop) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (fun l d =>
      Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d)) := by
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have start : PRun s (26 + 23) u (fun z => ∃ y, MmapPro u y ∧ FixedCall u y.ram z) :=
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapPro pc r.sp r.ret
      (by rw [r.second]; exact ff.len) (by rw [more.1]; exact ff.anon))).bind (m := 23) fun y hp =>
      (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.fixedUnmapCall hp (by rw [r.first]; exact ff.low)
        (by rw [more.1]; exact ff.fixed) (by rw [r.first]; exact ff.al) (by rw [r.first]; exact ff.inside)
        (by rw [r.first,r.second]; exact ff.fits))).weaken fun z c => ⟨y,hp,c⟩
  have imgU := imgX.frame r.protected
  have imgZ : ∀ {y z : View}, MmapPro u y → FixedCall u y.ram z → UserState.Image z.ram := fun hp c => by
    rw [c.ram]
    exact (imgU.frame (protectedScratch hp.frame)).frame (protectedScratch (pushScratch _ _))
  have seg := prunKept (k := k) (sig := sig) he sel mt0 start
    (fun z c q mt ready => by
      obtain ⟨y,hp,cz⟩ := q
      exact imageVia (imgZ hp cz) (matchTables mt) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
      obtain ⟨log1,_,sel1,k1,d1,z,⟨y,hp,cz⟩,mt1⟩ := post
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have va : u.regs[6] = cursor4K i := r.first.trans ff.va
      have fin : Direct.UserAlloc.pageUp u.regs[2] + u.regs[6] = cursor4K stop := by
        rw [r.second,r.first]; exact ff.finish
      have range := pfixedRangeJ hp cz (r.arena ar) r.proc (Nat.le_of_lt ff.lt) ff.hs va fin
      have seg2 := prrunKept (k := l1) (sig := sig) he sel1 mt1 range
        (fun z' c' q' mt' ready => imageVia (q'.mem.image (imgZ hp cz)) (matchTables mt') ready)
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
          Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
            FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
        (seg2.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl h) (fun {l2 c2} post2 => by
          obtain ⟨log2,_,sel2,k2,d2,wv,rd,mt2⟩ := post2
          have mem2 : restricted w c2.cpu.external :=
            restrictedSpan (model := c1) (log2.map fun _ _ _ _ _ h => (PLogR.vm (model := c1) h).step.2) mem1
          have dma2 : FlowCert.DmaBacked c2.cpu.external :=
            dmaSpan (model := c1) (log2.map fun _ _ _ _ _ h => PLogR.vm (model := c1) h) dma1
          have g2 : FixInv s u c2.cpu.external := (fixStart r (by exact ar) hp cz rd).transfer mt2.mem
          have kp (q : Nat) (hq : q < 32) (no : q ∉ [0,1,2,4,6,7,8,9,10,11]) : wv.regs[q] = z.regs[q] :=
            rd.regs q hq no
          have entry := Registry.PC.PhysicalJournal.Checked.Vm.fixedLoopEntry (u := u) rd.pc
            ((kp 13 (by decide) (by decide)).trans cz.r13) ((kp 14 (by decide) (by decide)).trans cz.r14)
            va fin ff.lt ff.hs
          have seg3 := prunKept (k := l2) (sig := sig) he sel2 mt2 (PRun.cert s entry)
            (fun z' c' q' mt' ready => imageVia sel2.image (by
              have t := matchTables mt'
              rw [q'.2.1] at t
              exact (frameSymm (matchTables mt2)).trans t) ready)
          obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
              Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
                FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
            (seg3.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l3 c3} post3 => by
              obtain ⟨log3,_,sel3,k3,d3,z3,⟨fh,ram3,sp3,bp3,_⟩,mt3⟩ := post3
              have mem3 := prestrictedSpan log3 mem2
              have dma3 := pdmaSpan log3 dma2
              have f3 : Frame Inputs c2.cpu.external c3.cpu.external := by
                have t := mt3.mem
                rw [ram3] at t
                exact (frameSymm mt2.mem).trans t
              have head : SmallHead u i stop (view c3) := by
                refine ⟨by rw [mt3.pc]; exact fh.pc,?_,?_,by rw [mt3.regs]; exact fh.bx,
                  by rw [mt3.regs]; exact fh.r13,by rw [mt3.regs]; exact fh.r14⟩
                · rw [mt3.regs,sp3,rd.sp]; decide
                · rw [mt3.regs,bp3,kp 5 (by decide) (by decide)]; exact cz.bp
              obtain ⟨m4,loop⟩ := psmallLoop (model := model) (sig := sig) he hw r.proc ff.hs
                (stop - (i+1)) i (k := l3) (b := c3) (by have := ff.lt; omega) head (g2.transfer f3)
                sel3 dma3 mem3
              obtain ⟨m5,total5⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
                  Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧
                    DataKept b d ∧ FlowCert.DmaBacked d.cpu.external ∧
                    ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
                loop (fun {l4 c4} post4 => by
                  obtain ⟨span4,_,sel4,k4,d4,dma4,_,g4,z4,ex4,mt4⟩ := post4
                  have nb : u.regs[6] ≠ KernelObjects.Dispatch.kBlock := by
                    have := ff.lt
                    have := ff.hs
                    rw [va,Ne,addr_eq]
                    change ¬ (cursor4K i).toNat = 0x4000000000000000
                    rw [cursor4K_nat (by omega)]
                    omega
                  obtain ⟨m6,fin⟩ := pmmapFinish (model := model) (sig := sig) he r ex4 mt4 g4 sel4 dma4 nb
                  refine ⟨m6,fin.weaken ?_⟩
                  rintro l5 c5 ⟨span5,sel5,k5,d5,dma5,z5,posted,mt5⟩
                  exact ⟨(log1.map fun _ _ _ _ _ h => .inl (.inl h)).trans ((log2.map fun _ _ _ _ _ h => .inl h).trans
                      ((log3.map fun _ _ _ _ _ h => .inl (.inl h)).trans (span4.trans span5))),sel5,
                    k1.trans (k2.trans (k3.trans (k4.trans k5))),d1.trans (d2.trans (d3.trans (d4.trans d5))),
                    dma5,z5,posted,mt5⟩)
              exact ⟨_,total5⟩)
          exact ⟨_,total3⟩)
      exact ⟨_,total2⟩)
  exact ⟨_,total⟩
end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
