import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.Guarantees.ClosurePipeHistory
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.Guarantees.FileHistorySpec
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessLaunchAssemble
import Kernel.Proofs.ProcessPipeCallJournalBoot
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessUser
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchAll
import Harness.Proofs.Guarantees.IngressOccupied
import Harness.Proofs.Guarantees.OccupancyFiles
import Harness.Proofs.ProcessWorkspaceStartViewExec
import Harness.Proofs.ProcessToolsCertifiedRet
import Harness.Proofs.ProcessToolsCertifiedAluMemAdd
import Harness.Proofs.ProcessToolsCertifiedAluMemAnd
import Harness.Proofs.ProcessToolsCertifiedMemcmp
import Harness.Proofs.ProcessToolsCertifiedAluMemSub
import Harness.Proofs.ProcessToolsCertifiedAluRegAdd
import Harness.Proofs.ProcessToolsCertifiedAluRegAnd
import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom007d
import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom0877
import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom0ffd
import Harness.Proofs.ProcessToolsCertifiedAluRegCmpFrom1879
import Harness.Proofs.ProcessToolsCertifiedAluRegOr
import Harness.Proofs.ProcessToolsCertifiedCarry
import Harness.Proofs.ProcessToolsCertifiedAluRegSub
import Harness.Proofs.ProcessToolsCertifiedAluRegTestFrom0033
import Harness.Proofs.ProcessToolsCertifiedAluRegTestFrom0c83
import Harness.Proofs.ProcessToolsCertifiedAluRegXorFrom0060
import Harness.Proofs.ProcessToolsCertifiedAluRegXorFrom0fc9
import Harness.Proofs.ProcessToolsCertifiedCmovcc
import Harness.Proofs.ProcessToolsCertifiedMoveMemMovFrom00ee
import Harness.Proofs.ProcessToolsCertifiedMoveMemMovFrom1bbd
import Harness.Proofs.ProcessToolsCertifiedMoveMemMovsxd
import Harness.Proofs.ProcessToolsCertifiedMoveMemMovzx
import Harness.Proofs.ProcessToolsCertifiedMoveRegLea
import Harness.Proofs.ProcessToolsCertifiedMoveRegMov
import Harness.Proofs.ProcessToolsCertifiedMoveRegMovsxd
import Harness.Proofs.ProcessToolsCertifiedMoveRegMovzx
import Harness.Proofs.ProcessToolsCertifiedNop
import Harness.Proofs.ProcessToolsCertifiedOtherBt
import Harness.Proofs.ProcessToolsCertifiedOtherCld
import Harness.Proofs.ProcessToolsCertifiedOtherMul
import Harness.Proofs.ProcessToolsCertifiedSetcc
import Harness.Proofs.ProcessToolsCertifiedShiftSar
import Harness.Proofs.ProcessToolsCertifiedShiftShl
import Harness.Proofs.ProcessToolsCertifiedShiftShr
import Harness.Proofs.ProcessToolsCertifiedUnaryRegDec
import Harness.Proofs.ProcessToolsCertifiedUnaryRegInc
import Harness.Proofs.ProcessToolsCertifiedUnaryRegNeg
import Harness.Proofs.ProcessToolsCertifiedUnaryRegNot

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

theorem siteFormsAtReturns (fault : SlotTransportFor Ret.noncanonicalForm) :
    SiteForms certifiedForm := by
  apply siteForms_of_residual
  exact {
    aluMemAdd := aluMemAdd_cert
    aluMemAnd := aluMemAnd_cert
    aluMemCmp := aluMemCmp_cert
    aluMemSub := aluMemSub_cert
    aluMemTest := aluMemTest_cert
    aluRegAdd := aluRegAdd_cert
    aluRegAnd := aluRegAnd_cert
    aluRegCmpFrom007d := aluRegCmpFrom007d_cert
    aluRegCmpFrom0877 := aluRegCmpFrom0877_cert
    aluRegCmpFrom0ffd := aluRegCmpFrom0ffd_cert
    aluRegCmpFrom1879 := aluRegCmpFrom1879_cert
    aluRegOr := aluRegOr_cert
    aluRegSbb := aluRegSbb_cert
    aluRegSub := aluRegSub_cert
    aluRegTestFrom0033 := aluRegTestFrom0033_cert
    aluRegTestFrom0c83 := aluRegTestFrom0c83_cert
    aluRegTestFrom1d01 := aluRegTestFrom1d01_cert
    aluRegXorFrom0060 := aluRegXorFrom0060_cert
    aluRegXorFrom0fc9 := aluRegXorFrom0fc9_cert
    cmovcc := cmovcc_cert
    moveMemMovFrom00ee := moveMemMovFrom00ee_cert
    moveMemMovFrom1bbd := moveMemMovFrom1bbd_cert
    moveMemMovsxd := moveMemMovsxd_cert
    moveMemMovzx := moveMemMovzx_cert
    moveRegLea := moveRegLea_cert
    moveRegMov := moveRegMov_cert
    moveRegMovsxd := moveRegMovsxd_cert
    moveRegMovzx := moveRegMovzx_cert
    nop := nop_cert
    otherBt := otherBt_cert
    otherCld := otherCld_cert
    otherMul := otherMul_cert
    setcc := setcc_cert
    shiftSar := shiftSar_cert
    shiftShl := shiftShl_cert
    shiftShr := shiftShr_cert
    stackTableRetSites := stackTableRetSites_cert_of fault
    unaryRegDec := unaryRegDec_cert
    unaryRegInc := unaryRegInc_cert
    unaryRegNeg := unaryRegNeg_cert
    unaryRegNot := unaryRegNot_cert
  }

end JobChannel.HTTPS.Agent.ProcessTools.Certified

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent
open Kernel.Proofs.Direct
open Harness.Spec.Runtime Harness.Spec.Headline
open ProcessWorkspace ProcessToolFiles

def ToolsReturnStep : Prop :=
  ProcessSlotTransport.SlotTransportFor ProcessTools.Certified.Ret.noncanonicalForm

end Harness.Proofs.Headline
