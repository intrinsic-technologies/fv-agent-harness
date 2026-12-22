import Harness.Proofs.PushSitesSpec
import Harness.Proofs.PushSitesRange
import Harness.Proofs.PushSitesBranch
import Harness.Proofs.PushSitesCall
import Harness.Proofs.PushSitesMemory
import Harness.Proofs.PushSitesRead
import Harness.Proofs.PushSitesRegisters
import Harness.Proofs.PushSitesStack

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem pushSiteOfForms (stack : StackStep) (alu : RegAluSteps) (logic : RegLogicSteps)
    (moves : RegMove.Transport) (cmov : CondStep) (short : JccRel8Step)
    (near : JccRel32Step) (jump : JmpRel8Step) (loads : LoadForms) (extend : ExtendSteps)
    (add : ReadAlu.AddR64M64) (sub : ReadAlu.SubR32M32) (store64 : MovStoreStep)
    (stores : StoreSteps) (calls : CallRelStep) (ret : RetStep) : PushSite := by
  intro r k t i p _ lo hi
  have all : PushSites r t := {
    atceb := PushSites.siteceb p stack
    atcec := PushSites.sitecec p
    atcef := PushSites.sitecef p stack
    atcf1 := PushSites.sitecf1 p stack
    atcf3 := PushSites.sitecf3 p stack
    atcf5 := PushSites.sitecf5 p stack
    atcf6 := PushSites.sitecf6 p loads
    atcfc := PushSites.sitecfc p alu
    atcff := PushSites.sitecff p logic
    atd01 := PushSites.sited01 p alu
    atd04 := PushSites.sited04 p near
    atd0a := PushSites.sited0a p loads
    atd10 := PushSites.sited10 p moves
    atd12 := PushSites.sited12 p sub
    atd18 := PushSites.sited18 p
    atd1f := PushSites.sited1f p alu
    atd22 := PushSites.sited22 p near
    atd28 := PushSites.sited28 p moves
    atd2e := PushSites.sited2e p moves
    atd35 := PushSites.sited35 p loads
    atd3b := PushSites.sited3b p alu
    atd3e := PushSites.sited3e p cmov
    atd42 := PushSites.sited42 p alu
    atd44 := PushSites.sited44 p near
    atd4a := PushSites.sited4a p alu
    atd4d := PushSites.sited4d p extend
    atd54 := PushSites.sited54 p alu
    atd57 := PushSites.sited57 p cmov
    atd5b := PushSites.sited5b p alu
    atd5e := PushSites.sited5e p
    atd61 := PushSites.sited61 p cmov
    atd65 := PushSites.sited65 p alu
    atd68 := PushSites.sited68 p moves
    atd6d := PushSites.sited6d p
    atd70 := PushSites.sited70 p calls
    atd75 := PushSites.sited75 p logic
    atd77 := PushSites.sited77 p short
    atd79 := PushSites.sited79 p loads
    atd7f := PushSites.sited7f p loads
    atd85 := PushSites.sited85 p alu
    atd87 := PushSites.sited87 p short
    atd89 := PushSites.sited89 p calls
    atd8e := PushSites.sited8e p add
    atd95 := PushSites.sited95 p store64
    atd9c := PushSites.sited9c p loads
    atda2 := PushSites.siteda2 p loads
    atda8 := PushSites.siteda8 p alu
    atdab := PushSites.sitedab p stores
    atdb2 := PushSites.sitedb2 p moves
    atdb5 := PushSites.sitedb5 p alu
    atdb7 := PushSites.sitedb7 p
    atdbe := PushSites.sitedbe p moves
    atdc1 := PushSites.sitedc1 p alu
    atdc4 := PushSites.sitedc4 p near
    atdca := PushSites.sitedca p jump
    atdcc := PushSites.sitedcc p moves
    atdd1 := PushSites.sitedd1 p moves
    atdd3 := PushSites.sitedd3 p stack
    atdd4 := PushSites.sitedd4 p stack
    atdd6 := PushSites.sitedd6 p stack
    atdd8 := PushSites.sitedd8 p stack
    atdda := PushSites.sitedda p stack
    atddb := PushSites.siteddb p ret
  }
  intro j s u bytes h
  exact all.range i lo hi h

end JobChannel.HTTPS.Agent.ServiceElf.Transport
