import Lean
import Kernel.Proofs.FamilyPathsString
import Kernel.Proofs.NicAdminMacTrackRxCheck
import Kernel.Proofs.UserCopyRunStrPublic

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Live ByteAt Stored test_byte test_result)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s k p : Addr} {x y : View} {v : BitVec 8}

theorem readTameP (a : Live i s k x y) (pc : y.pc = 0x205dfc) (pa : y.regs[0] = p)
    (inside : (c6iMetalLayout.slotRange i).contains p)
    (back : UserRun.SlotBacked y.ram i)
    (priv : C → ¬ Kernel.Spec.PageTable.privatePage.contains p)
    (kfree : ∀ q, K q → ¬ KStack q) :
    HighCert.ATrackTP w C K D J 9 y (ByteAt i s k p x y) := by
  have lo : (c6iMetalLayout.slotBase i).toNat ≤ p.toNat := inside.1
  have hi : p.toNat + 1 ≤ (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i := inside.2
  have high := (Direct.HighCopy.slot i lo hi).lo
  have data : Direct.HighCert.Read y.ram (Direct.HighCopy.kva p) p 1 :=
    Direct.HighCopy.slot_region lo hi back
  have stable : Direct.HighCert.Dma p → D p := by unfold Direct.HighCert.Dma; omega
  refine HighCert.ATrackTP.bind (k := 1)
    (HighCert.ATrackTP.ofStack (UserCopy.Str.direct_map a pc pa high) kfree) ?_
  intro u h
  obtain ⟨b,ip,ptr,mem⟩ := h
  refine HighCert.ATrackTP.memory (HighCert.ip205e1c p stable)
    (Direct.UserCopy.Str.public_load inside)
    (fun c _ => SysTransition.read8_private p 1 _ _ fun j hj => by
      have : j = 0 := by omega
      subst this; simpa [bump] using priv c)
    ip ?_ (by intro _ _ _ h; contradiction) (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
    (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · change Direct.HighCert.Read u.ram (u.regs[2]+0) p 1
    simpa [mem,ptr] using data
  apply HighCert.ATrackTP.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [Direct.HighCert.Form.read8,Effect.apply,Write.ram,View.put,gprNumber,
    AddrMode.tail,Disp.bytes,b.sp,b.bp,b.slot,b.va,b.len,b.pos,mem,ip]

section
open Lean Meta Elab Command

private def strPublic (env : Environment) (world : Expr) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us =>
      let dst := if (``HighCert.ATrackT).isPrefixOf n then
          n.replacePrefix ``HighCert.ATrackT ``HighCert.ATrackTP
        else if n == ``Direct.PrepCopy.Pipe.tameJcc then ``Direct.PrepCopy.Pipe.tameJccP
        else if (`Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str).isPrefixOf n then
          n.appendAfter "P"
        else n
      if dst != n && env.contains dst then some (mkApp (mkConst dst us) world) else none
    | _ => none

elab "str_public " id:ident : command => liftTermElabM do
  let env ← getEnv
  let name := `Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str ++ id.getId
  let some (.thmInfo d) := env.find? name | throwError "Expected a string track at {name}"
  unless d.type.getUsedConstants.contains ``HighCert.ATrackT do
    throwError "Missing annotated track at {name}"
  withLocalDecl `w .implicit (mkConst ``Kernel.Spec.World.InitialWorld) fun world => do
    let ty ← mkForallFVars #[world] (strPublic env world d.type)
    let proof ← mkLambdaFVars #[world] (strPublic env world d.value)
    let dst := name.appendAfter "P"
    addDecl (.thmDecl { name := dst, type := ty, value := proof, levelParams := d.levelParams })
end

str_public storeTame
str_public Located.copyTame
str_public tameLoop
str_public copyTame
str_public entryTame

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
