import Kernel.Proofs.ColdGuardRngMetaArgs
import Kernel.Proofs.ColdGuardRngMetaCall
import Kernel.Proofs.ColdGuardRngMetaLoop

namespace Kernel.Proofs.Direct.PrepMap.Meta
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Post (l : Loader) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20a93d
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  cmd : y.regs[3] = l.cmd
  count : y.regs[12] = bump l.sources.length
  info : y.regs[15] = l.info
  frame : Frame OutsideStack m y.ram
  infoSpan : Stored y.ram 0x123ff30 ⟨l.info,52⟩
  mapSpan : Stored y.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩
  modsSpan : Stored y.ram 0x123ff40 ⟨l.mods,16*l.sources.length⟩
  cmdSpan : Stored y.ram 0x123ff48 ⟨l.cmd,256⟩

structure Prepared (l : Loader) (m : Ram) (s : Scan) (y : View) : Prop where
  pc : y.pc = 0x20a722
  ax : y.regs[0] = 1
  regs : RegsOK l (bump s.conventional) y
  cmd : y.regs[3] = l.cmd
  stack : Stack y.ram
  frame : Frame OutsideStack m y.ram
  infoSpan : Stored y.ram 0x123ff30 ⟨l.info,52⟩
  mapSpan : Stored y.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩
  modsSpan : Stored y.ram 0x123ff40 (Meta.mods l)
  cmdSpan : Stored y.ram 0x123ff48 (Meta.cmd l)

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {x y : View} {s : Scan} {m : Ram}

theorem RegsOK.after {bound a ret : Addr} {r : PhysRange} (regs : RegsOK l bound x)
    (retState : Called x a r ret y) : RegsOK l bound y :=
  ⟨retState.sp, (retState.keep 5 (by decide) (by decide)).trans regs.bp,
    (retState.keep 12 (by decide) (by decide)).trans regs.count,
    (retState.keep 14 (by decide) (by decide)).trans regs.conv,
    (retState.keep 15 (by decide) (by decide)).trans regs.info⟩

theorem slotMods : Slot 0x123ff40 := by unfold Slot; decide
theorem slotCmd : Slot 0x123ff48 := by unfold Slot; decide

def prepareCost (l : Loader) := 11 + (callCost (mods l) + (6 + callCost (cmd l)))

theorem prepare (h : l.Valid w env x.ram) (stack : Stack x.ram)
    (ip : x.pc = 0x20a6ce) (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (info : x.regs[15] = l.info) (conv : x.regs[6] = bump s.conventional)
    (infoSpan : Stored x.ram 0x123ff30 ⟨l.info,52⟩)
    (mapSpan : Stored x.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩) :
    PrepCert.Cert w l (prepareCost l) x (Prepared l x.ram s) := by
  have pos : 0 < (mods l).size := by
    change 0 < 16*l.sources.length
    rw [count h] <;> decide
  refine (argMods h ip sp bp info).bind fun u a => ?_
  have stackU : Stack u.ram := a.ram.symm ▸ stack
  refine (call (r := mods l) (ret := 0x20a703) ip20a6fe (by decide +kernel)
    (by decide) (by unfold inText; decide) (LoaderSpan.descriptors_ok h).1 pos slotMods
    stackU a.pcEq a.regs.sp a.dx a.di a.si).bind fun v b => ?_
  have frameV := b.frame
  have earlyV := b.earlier
  rw [a.ram] at frameV earlyV
  have infoV := preserve slotMods earlyV infoSpan (by decide) (by decide)
  have mapV := preserve slotMods earlyV mapSpan (by decide) (by decide)
  have regsV := a.regs.after b
  rw [conv] at regsV
  refine (argCmd (valid_stack h frameV) b.pc regsV b.ax).bind fun z c => ?_
  have stackZ : Stack z.ram := c.1.ram.symm ▸ b.stack
  refine (call (r := cmd l) (ret := 0x20a722) ip20a71d (by decide +kernel)
    (by decide) (by unfold inText; decide) h.commandLine.1 (by change 0 < 256; decide) slotCmd
    stackZ c.1.pcEq c.1.regs.sp c.1.dx c.1.di c.1.si).weaken fun _ d => ?_
  have frameY := d.frame
  have earlyY := d.earlier
  rw [c.1.ram] at frameY earlyY
  exact ⟨d.pc,d.ax,c.1.regs.after d,(d.keep 3 (by decide) (by decide)).trans c.2,
    d.stack,frameV.trans frameY,
    preserve slotCmd earlyY infoV (by decide) (by decide),
    preserve slotCmd earlyY mapV (by decide) (by decide),
    preserve slotCmd earlyY b.stored (by decide) (by decide),d.stored⟩

theorem Prepared.post (p : Prepared l m s x) (out : Cursor x 0x20a93d 2 y) :
    Post l m y := by
  refine ⟨out.ip,(out.keep 4 (by decide) (by decide)).trans p.regs.sp,
    (out.keep 5 (by decide) (by decide)).trans p.regs.bp,
    (out.keep 3 (by decide) (by decide)).trans p.cmd,
    (out.keep 12 (by decide) (by decide)).trans p.regs.count,
    (out.keep 15 (by decide) (by decide)).trans p.regs.info,?_,?_,?_,?_,?_⟩
  all_goals rw [out.ram]
  · exact p.frame
  · exact p.infoSpan
  · exact p.mapSpan
  · exact p.modsSpan
  · exact p.cmdSpan

def loopCost (l : Loader) := 5 + (visitCost (mods l) + (3 + (visitCost (cmd l) + 3)))

theorem loop (p : Prepared l m s x) (hm : FitsConventional s (mods l))
    (hc : FitsConventional s (cmd l)) :
    PrepCert.Cert w l (loopCost l) x (Post l m) := by
  refine (enterLoop p.pc p.ax).bind fun _ start => ?_
  refine (visit start p.regs.bp p.regs.conv p.stack slotMods rfl p.modsSpan hm).bind
    fun _ first => ?_
  refine (advance (dest := 0x20a742) (b := false) first (by decide +kernel)
    (by decide +kernel) (by unfold inText; decide)).bind fun _ next => ?_
  refine (visit next p.regs.bp p.regs.conv p.stack slotCmd rfl p.cmdSpan hc).bind
    fun _ second => ?_
  exact (advance (dest := 0x20a93d) (b := true) second (by decide +kernel)
    (by decide +kernel) (by unfold inText; decide)).weaken fun _ out => p.post out

theorem cert (w : InitialWorld) (l : Loader) (env : PlatformEnv) (s : Scan) :
    ∃ n, ∀ x : View, l.Valid w env x.ram → Stack x.ram → Scan.Seen l l.entries.length s →
      x.pc = 0x20a6ce → x.regs[4] = 0x123fef0 → x.regs[5] = 0x123fff0 →
      x.regs[15] = l.info → x.regs[6] = bump s.conventional →
      Stored x.ram 0x123ff30 ⟨l.info,52⟩ →
      Stored x.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩ →
      PrepCert.Cert w l n x (Post l x.ram) := by
  refine ⟨prepareCost l + loopCost l,?_⟩
  intro x h stack seen ip sp bp info conv infoSpan mapSpan
  obtain ⟨_,hm,hc⟩ := seen.fits h
  exact (prepare (s := s) h stack ip sp bp info conv infoSpan mapSpan).bind fun _ p => loop p hm hc

end Kernel.Proofs.Direct.PrepMap.Meta
